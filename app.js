"use strict";

(function () {
  /* =========================================================
     1. PURE-JS SHA-256 & OFFLINE ENCRYPTION LAYER (.clinicdb)
     ========================================================= */
  var STORAGE_KEY = "margalla_medhub_encrypted_db_v1";
  var SESSION_KEY = "margalla_medhub_active_session_v1";
  var LAST_EXPORT_KEY = "margalla_medhub_last_manual_export_v1";
  var DB_EXPORT_REMINDER_DAYS = 7;
  var DB_BACKUP_CHECK_INTERVAL_MS = 60 * 1000;
  var DB_MASTER_SECRET = "Margalla-MedHub-ICT-2026-Clinic-Key";
  var DB_FORMAT_PREFIX = "MMHUB1";
  var exportReminderDismissed = false;
  var dbBackupCheckTimerId = null;
  var dbBackupToastTimeoutId = null;
  var dbBackupToastNotifiedThisSession = false;

  function encodeUtf8Bytes(str) {
    var bytes = [];
    for (var i = 0; i < str.length; i++) {
      var code = str.charCodeAt(i);
      if (code < 0x80) {
        bytes.push(code);
      } else if (code < 0x800) {
        bytes.push(0xc0 | (code >> 6), 0x80 | (code & 0x3f));
      } else if (code >= 0xd800 && code <= 0xdbff && i + 1 < str.length) {
        var next = str.charCodeAt(i + 1);
        if (next >= 0xdc00 && next <= 0xdfff) {
          var cp = ((code - 0xd800) << 10) + (next - 0xdc00) + 0x10000;
          bytes.push(
            0xf0 | (cp >> 18),
            0x80 | ((cp >> 12) & 0x3f),
            0x80 | ((cp >> 6) & 0x3f),
            0x80 | (cp & 0x3f)
          );
          i++;
        } else {
          bytes.push(0xef, 0xbf, 0xbd);
        }
      } else {
        bytes.push(0xe0 | (code >> 12), 0x80 | ((code >> 6) & 0x3f), 0x80 | (code & 0x3f));
      }
    }
    return bytes;
  }

  function decodeUtf8Bytes(bytes) {
    var out = "";
    var i = 0;
    while (i < bytes.length) {
      var b0 = bytes[i++];
      if (b0 < 0x80) {
        out += String.fromCharCode(b0);
      } else if ((b0 & 0xe0) === 0xc0 && i < bytes.length) {
        var b1 = bytes[i++];
        out += String.fromCharCode(((b0 & 0x1f) << 6) | (b1 & 0x3f));
      } else if ((b0 & 0xf0) === 0xe0 && i + 1 < bytes.length) {
        var c1 = bytes[i++];
        var c2 = bytes[i++];
        out += String.fromCharCode(((b0 & 0x0f) << 12) | ((c1 & 0x3f) << 6) | (c2 & 0x3f));
      } else if ((b0 & 0xf8) === 0xf0 && i + 2 < bytes.length) {
        var d1 = bytes[i++];
        var d2 = bytes[i++];
        var d3 = bytes[i++];
        var cp = ((b0 & 0x07) << 18) | ((d1 & 0x3f) << 12) | ((d2 & 0x3f) << 6) | (d3 & 0x3f);
        cp -= 0x10000;
        out += String.fromCharCode(0xd800 + (cp >> 10), 0xdc00 + (cp & 0x3ff));
      } else {
        out += "\ufffd";
      }
    }
    return out;
  }

  var SHA256_K = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
  ];

  function rotr(value, bits) {
    return (value >>> bits) | (value << (32 - bits));
  }

  function sha256Bytes(inputStr) {
    var msg = encodeUtf8Bytes(String(inputStr));
    var bitLen = msg.length * 8;
    msg.push(0x80);
    while ((msg.length % 64) !== 56) {
      msg.push(0x00);
    }
    var highBits = Math.floor(bitLen / 0x100000000);
    var lowBits = bitLen >>> 0;
    msg.push(
      (highBits >>> 24) & 0xff,
      (highBits >>> 16) & 0xff,
      (highBits >>> 8) & 0xff,
      highBits & 0xff,
      (lowBits >>> 24) & 0xff,
      (lowBits >>> 16) & 0xff,
      (lowBits >>> 8) & 0xff,
      lowBits & 0xff
    );

    var h0 = 0x6a09e667;
    var h1 = 0xbb67ae85;
    var h2 = 0x3c6ef372;
    var h3 = 0xa54ff53a;
    var h4 = 0x510e527f;
    var h5 = 0x9b05688c;
    var h6 = 0x1f83d9ab;
    var h7 = 0x5be0cd19;

    var w = new Array(64);
    for (var offset = 0; offset < msg.length; offset += 64) {
      for (var i = 0; i < 16; i++) {
        var idx = offset + i * 4;
        w[i] =
          ((msg[idx] << 24) | (msg[idx + 1] << 16) | (msg[idx + 2] << 8) | msg[idx + 3]) >>> 0;
      }
      for (var j = 16; j < 64; j++) {
        var s0 = rotr(w[j - 15], 7) ^ rotr(w[j - 15], 18) ^ (w[j - 15] >>> 3);
        var s1 = rotr(w[j - 2], 17) ^ rotr(w[j - 2], 19) ^ (w[j - 2] >>> 10);
        w[j] = (w[j - 16] + s0 + w[j - 7] + s1) >>> 0;
      }

      var a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, h = h7;
      for (var r = 0; r < 64; r++) {
        var S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
        var ch = (e & f) ^ (~e & g);
        var temp1 = (h + S1 + ch + SHA256_K[r] + w[r]) >>> 0;
        var S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
        var maj = (a & b) ^ (a & c) ^ (b & c);
        var temp2 = (S0 + maj) >>> 0;

        h = g;
        g = f;
        f = e;
        e = (d + temp1) >>> 0;
        d = c;
        c = b;
        b = a;
        a = (temp1 + temp2) >>> 0;
      }

      h0 = (h0 + a) >>> 0;
      h1 = (h1 + b) >>> 0;
      h2 = (h2 + c) >>> 0;
      h3 = (h3 + d) >>> 0;
      h4 = (h4 + e) >>> 0;
      h5 = (h5 + f) >>> 0;
      h6 = (h6 + g) >>> 0;
      h7 = (h7 + h) >>> 0;
    }

    var words = [h0, h1, h2, h3, h4, h5, h6, h7];
    var outBytes = [];
    for (var k = 0; k < words.length; k++) {
      outBytes.push(
        (words[k] >>> 24) & 0xff,
        (words[k] >>> 16) & 0xff,
        (words[k] >>> 8) & 0xff,
        words[k] & 0xff
      );
    }
    return outBytes;
  }

  function sha256(str) {
    var bytes = sha256Bytes(str);
    var hex = "";
    for (var i = 0; i < bytes.length; i++) {
      hex += (bytes[i] < 16 ? "0" : "") + bytes[i].toString(16);
    }
    return hex;
  }

  function bytesToBase64(bytes) {
    var binary = "";
    var chunkSize = 0x4000;
    for (var i = 0; i < bytes.length; i += chunkSize) {
      var chunk = bytes.slice(i, i + chunkSize);
      binary += String.fromCharCode.apply(null, chunk);
    }
    return btoa(binary);
  }

  function base64ToBytes(b64) {
    var binary = atob(b64);
    var bytes = new Array(binary.length);
    for (var i = 0; i < binary.length; i++) {
      bytes[i] = binary.charCodeAt(i) & 0xff;
    }
    return bytes;
  }

  function generateSaltHex(len) {
    var hex = "";
    for (var i = 0; i < len; i++) {
      var byte = Math.floor(Math.random() * 256);
      hex += (byte < 16 ? "0" : "") + byte.toString(16);
    }
    return hex;
  }

  function encryptDatabase(dbObj) {
    var jsonStr = JSON.stringify(dbObj);
    var plainBytes = encodeUtf8Bytes(jsonStr);
    var saltHex = generateSaltHex(8);
    var cipherBytes = new Array(plainBytes.length);

    var blockIdx = 0;
    var keyBlock = [];
    for (var i = 0; i < plainBytes.length; i++) {
      if (i % 32 === 0) {
        keyBlock = sha256Bytes(DB_MASTER_SECRET + ":" + saltHex + ":" + blockIdx);
        blockIdx++;
      }
      cipherBytes[i] = plainBytes[i] ^ keyBlock[i % 32];
    }

    var cipherBase64 = bytesToBase64(cipherBytes);
    var integrity = sha256(DB_FORMAT_PREFIX + ":" + saltHex + ":" + cipherBase64 + ":" + DB_MASTER_SECRET);
    return DB_FORMAT_PREFIX + "." + saltHex + "." + integrity + "." + cipherBase64;
  }

  function decryptDatabase(payload) {
    if (typeof payload !== "string") {
      throw new Error("Invalid database payload.");
    }
    var trimmed = payload.trim();
    var parts = trimmed.split(".");
    if (parts.length !== 4 || parts[0] !== DB_FORMAT_PREFIX) {
      throw new Error("Unrecognized .clinicdb file header.");
    }
    var saltHex = parts[1];
    var expectedIntegrity = parts[2];
    var cipherBase64 = parts[3];

    var actualIntegrity = sha256(
      DB_FORMAT_PREFIX + ":" + saltHex + ":" + cipherBase64 + ":" + DB_MASTER_SECRET
    );
    if (actualIntegrity !== expectedIntegrity) {
      throw new Error("Database integrity checksum mismatch. File may be corrupted or modified.");
    }

    var cipherBytes = base64ToBytes(cipherBase64);
    var plainBytes = new Array(cipherBytes.length);
    var blockIdx = 0;
    var keyBlock = [];
    for (var i = 0; i < cipherBytes.length; i++) {
      if (i % 32 === 0) {
        keyBlock = sha256Bytes(DB_MASTER_SECRET + ":" + saltHex + ":" + blockIdx);
        blockIdx++;
      }
      plainBytes[i] = cipherBytes[i] ^ keyBlock[i % 32];
    }

    var jsonStr = decodeUtf8Bytes(plainBytes);
    var parsed = JSON.parse(jsonStr);
    if (!parsed || !Array.isArray(parsed.users) || !Array.isArray(parsed.doctors) || !Array.isArray(parsed.medicines)) {
      throw new Error("Database schema validation failed.");
    }
    return parsed;
  }

  /* =========================================================
     2. SEED DATA & STATE MANAGEMENT
     ========================================================= */
  var DEFAULT_BRAND_COLOR = "#0f766e";
  var BRAND_PRESETS = [
    { name: "Clinical Teal", hex: "#0f766e" },
    { name: "Medical Cobalt", hex: "#1d4ed8" },
    { name: "Emerald Care", hex: "#15803d" },
    { name: "Deep Indigo", hex: "#4338ca" },
    { name: "Burgundy Care", hex: "#9f1239" },
    { name: "Obsidian Slate", hex: "#334155" }
  ];

  function createSeedDatabase() {
    return {
      version: 1,
      settings: {
        brandColor: DEFAULT_BRAND_COLOR,
        lastManualDbExportAt: "2026-11-18T09:00:00"
      },
      users: [
        {
          id: "u-admin-1",
          username: "Danial",
          passwordHash: sha256("Danial123"),
          role: "admin",
          fullName: "Dr. Fazlullah (Director)",
          phone: "+92-51-5550101"
        },
        {
          id: "u-doc-1",
          username: "doctor",
          passwordHash: sha256("doc123"),
          role: "doctor",
          fullName: "Dr. Tariq Mahmood",
          phone: "+92-300-5550142",
          doctorId: "doc-1"
        },
        {
          id: "u-pharma-1",
          username: "pharma",
          passwordHash: sha256("pharma123"),
          role: "pharmacist",
          fullName: "Hina Nawaz, RPh",
          phone: "+92-321-5550198"
        },
        {
          id: "u-pat-1",
          username: "patient",
          passwordHash: sha256("pat123"),
          role: "patient",
          fullName: "Ayesha Siddiqui",
          phone: "+92-300-5551204",
          dob: "1996-04-14",
          gender: "Female"
        },
        {
          id: "u-pat-2",
          username: "bilal",
          passwordHash: sha256("pat123"),
          role: "patient",
          fullName: "Bilal Ahmed",
          phone: "+92-333-5559821",
          dob: "1988-09-02",
          gender: "Male"
        },
        {
          id: "u-pat-3",
          username: "sana",
          passwordHash: sha256("pat123"),
          role: "patient",
          fullName: "Sana Farooq",
          phone: "+92-345-5554410",
          dob: "1993-12-19",
          gender: "Female"
        }
      ],
      doctors: [
        {
          id: "doc-1",
          name: "Dr. Fazlullah ",
          degree: "MBBS, FCPS Part(ii) (Medicine)",
          specialty: "Gestro",
          experience: 14,
          fee: 3000
        },
        {
          id: "doc-2",
          name: "Dr. Ikram ullah ",
          degree: "MBBS, FCPS (Medicine)",
          specialty: "Medicine",
          experience: 8,
          fee: 1500
        },
        {
          id: "doc-3",
          name: "Dr. Ameer Hamza ",
          degree: "MBBS,",
          specialty: "Medicine ",
          experience: 7,
          fee: 1500
        },
        {
          id: "doc-4",
          name: "Dr. Mehwish Malik",
          degree: "MBBS, FCPS (Dermatology)",
          specialty: "Dermatology",
          experience: 8,
          fee: 1500
        }
      ],
      medicines: [
        {
          id: "med-1",
          name: "Panadol 500mg (100 Tablets)",
          category: "Pain & Fever",
          supplier: "GSK Pakistan Distributors",
          wholesaleCost: 220,
          retailPrice: 310,
          stock: 42
        },
        {
          id: "med-2",
          name: "Augmentin 625mg (14 Tablets)",
          category: "Antibiotics",
          supplier: "Margalla Pharma Supply",
          wholesaleCost: 340,
          retailPrice: 460,
          stock: 7
        },
        {
          id: "med-3",
          name: "Glucophage 500mg (50 Tablets)",
          category: "Chronic Care",
          supplier: "Martin Dow Regional",
          wholesaleCost: 190,
          retailPrice: 270,
          stock: 28
        },
        {
          id: "med-4",
          name: "Ascorbic Acid Vitamin C (30s)",
          category: "Vitamins & First Aid",
          supplier: "NutraCare Islamabad",
          wholesaleCost: 180,
          retailPrice: 260,
          stock: 6
        },
        {
          id: "med-5",
          name: "Omeprazole 20mg Capsules (14s)",
          category: "Chronic Care",
          supplier: "Getz Pharma Depot",
          wholesaleCost: 150,
          retailPrice: 220,
          stock: 34
        },
        {
          id: "med-6",
          name: "Digital Infrared Thermometer",
          category: "Medical Devices",
          supplier: "MedEquip Rawalpindi",
          wholesaleCost: 1450,
          retailPrice: 2100,
          stock: 12
        }
      ],
      appointments: [
        {
          id: "appt-1001",
          doctorId: "doc-1",
          doctorName: "Dr. Tariq Mahmood",
          specialty: "Internal Medicine",
          patientUsername: "patient",
          patientName: "Ayesha Siddiqui",
          patientPhone: "+92-300-5551204",
          patientDob: "1996-04-14",
          patientGender: "Female",
          date: "2026-11-24",
          time: "11:00 AM",
          reason: "Persistent cough and seasonal fever for 3 days",
          baseFee: 2000,
          discountPercent: 10,
          discountAmount: 200,
          finalFee: 1800,
          status: "Completed",
          createdAt: "2026-11-23T09:15:00",
          prescription: {
            diagnosis: "Acute Upper Respiratory Tract Infection",
            medications:
              "1. Tab Augmentin 625mg — 1 tab twice daily after meals for 5 days\n2. Tab Panadol 500mg — 1 tab every 8 hours if fever > 100F",
            notes: "Hydration, warm saline gargles, avoid cold drinks.",
            followUp: "2026-11-30",
            prescribedBy: "Dr. Tariq Mahmood",
            prescribedAt: "2026-11-24T11:25:00"
          }
        },
        {
          id: "appt-1002",
          doctorId: "doc-2",
          doctorName: "Dr. Nadia Qureshi",
          specialty: "Cardiology",
          patientUsername: "bilal",
          patientName: "Bilal Ahmed",
          patientPhone: "+92-333-5559821",
          patientDob: "1988-09-02",
          patientGender: "Male",
          date: "2026-11-28",
          time: "02:00 PM",
          reason: "Routine blood pressure monitoring and ECG review",
          baseFee: 3000,
          discountPercent: 10,
          discountAmount: 300,
          finalFee: 2700,
          status: "Scheduled",
          createdAt: "2026-11-26T14:20:00",
          prescription: null
        },
        {
          id: "appt-1003",
          doctorId: "doc-1",
          doctorName: "Dr. Tariq Mahmood",
          specialty: "Internal Medicine",
          patientUsername: "patient",
          patientName: "Ayesha Siddiqui",
          patientPhone: "+92-300-5551204",
          patientDob: "1996-04-14",
          patientGender: "Female",
          date: "2026-11-29",
          time: "04:30 PM",
          reason: "Follow-up assessment for vitamin levels & fatigue",
          baseFee: 2000,
          discountPercent: 10,
          discountAmount: 200,
          finalFee: 1800,
          status: "Scheduled",
          createdAt: "2026-11-27T08:05:00",
          prescription: null
        },
        {
          id: "appt-0999",
          doctorId: "doc-1",
          doctorName: "Dr. Tariq Mahmood",
          specialty: "Internal Medicine",
          patientUsername: "patient",
          patientName: "Ayesha Siddiqui",
          patientPhone: "+92-300-5551204",
          patientDob: "1996-04-14",
          patientGender: "Female",
          date: "2026-10-19",
          time: "11:00 AM",
          reason: "Mild gastric acidity and post-meal discomfort",
          baseFee: 2000,
          discountPercent: 10,
          discountAmount: 200,
          finalFee: 1800,
          status: "Completed",
          createdAt: "2026-10-18T10:15:00",
          prescription: {
            diagnosis: "Mild Acid Peptic Dyspepsia",
            medications:
              "1. Cap Omeprazole 20mg — 1 cap before breakfast for 14 days\n2. Tab Panadol 500mg — 1 tab SOS for headache",
            notes: "Improving appetite. Avoid spicy meals and late-night tea.",
            followUp: "2026-11-05",
            prescribedBy: "Dr. Tariq Mahmood",
            prescribedAt: "2026-10-19T11:20:00"
          }
        },
        {
          id: "appt-0998",
          doctorId: "doc-1",
          doctorName: "Dr. Tariq Mahmood",
          specialty: "Internal Medicine",
          patientUsername: "patient",
          patientName: "Ayesha Siddiqui",
          patientPhone: "+92-300-5551204",
          patientDob: "1996-04-14",
          patientGender: "Female",
          date: "2026-09-12",
          time: "09:30 AM",
          reason: "High fever, severe body aches, and sore throat",
          baseFee: 2000,
          discountPercent: 10,
          discountAmount: 200,
          finalFee: 1800,
          status: "Completed",
          createdAt: "2026-09-11T17:40:00",
          prescription: {
            diagnosis: "Acute Bacterial Pharyngitis",
            medications:
              "1. Tab Augmentin 625mg — 1 tab twice daily for 7 days\n2. Tab Panadol 500mg — 1 tab every 6 hours for fever\n3. Ascorbic Acid Vitamin C — 1 tab daily for 10 days",
            notes: "Acute fever 101.8F at presentation. Complete full antibiotic course and rest.",
            followUp: "2026-09-20",
            prescribedBy: "Dr. Tariq Mahmood",
            prescribedAt: "2026-09-12T09:50:00"
          }
        }
      ],
      transactions: [
        {
          id: "txn-501",
          type: "PURCHASE",
          description: "Initial Stock Order: Panadol 500mg (50 units @ Rs. 220)",
          amount: 11000,
          actor: "Hina Nawaz, RPh",
          timestamp: "2026-11-20T09:00:00"
        },
        {
          id: "txn-502",
          type: "PURCHASE",
          description: "Initial Stock Order: Digital Infrared Thermometer (14 units @ Rs. 1,450)",
          amount: 20300,
          actor: "Hina Nawaz, RPh",
          timestamp: "2026-11-21T10:30:00"
        },
        {
          id: "txn-503",
          type: "SALE",
          description: "Consultation Fee — Dr. Tariq Mahmood (Ayesha Siddiqui, 10% Member Discount)",
          amount: 1800,
          actor: "Ayesha Siddiqui",
          timestamp: "2026-11-23T09:15:00"
        },
        {
          id: "txn-504",
          type: "SALE",
          description: "Pharmacy Dispensing (Panadol x8, Digital Thermometer x2, Augmentin x5)",
          amount: 8980,
          actor: "Walk-in & Clinic Patients",
          timestamp: "2026-11-25T16:40:00"
        },
        {
          id: "txn-505",
          type: "SALE",
          description: "Consultation Fee — Dr. Nadia Qureshi (Bilal Ahmed, 10% Member Discount)",
          amount: 2700,
          actor: "Bilal Ahmed",
          timestamp: "2026-11-26T14:20:00"
        },
        {
          id: "txn-506",
          type: "SALE",
          description: "Consultation Fee — Dr. Tariq Mahmood (Ayesha Siddiqui, 10% Member Discount)",
          amount: 1800,
          actor: "Ayesha Siddiqui",
          timestamp: "2026-11-27T08:05:00"
        },
        {
          id: "txn-507",
          type: "SALE",
          description: "Pharmacy Dispensing (Glucophage x12, Omeprazole x15, Vitamin C x10)",
          amount: 9140,
          actor: "Sana Farooq",
          timestamp: "2026-11-27T09:10:00"
        }
      ],
      auditLogs: [
        {
          id: "aud-1",
          timestamp: "2026-11-27T08:05:00",
          actor: "Ayesha Siddiqui",
          role: "patient",
          action: "Appointment Booked",
          details: "Booked Dr. Tariq Mahmood for 2026-11-29 04:30 PM (Rs. 1,800 after 10% member discount).",
          category: "INFO"
        },
        {
          id: "aud-2",
          timestamp: "2026-11-26T14:20:00",
          actor: "Bilal Ahmed",
          role: "patient",
          action: "Appointment Booked",
          details: "Booked Dr. Nadia Qureshi for 2026-11-28 02:00 PM (Rs. 2,700 after 10% member discount).",
          category: "INFO"
        },
        {
          id: "aud-3",
          timestamp: "2026-11-24T11:25:00",
          actor: "Dr. Tariq Mahmood",
          role: "doctor",
          action: "E-Prescription Issued",
          details: "Completed consultation appt-1001 for Ayesha Siddiqui.",
          category: "INFO"
        },
        {
          id: "aud-4",
          timestamp: "2026-11-21T10:30:00",
          actor: "Hina Nawaz, RPh",
          role: "pharmacist",
          action: "Inventory Restocked",
          details: "Recorded purchase of 14 Digital Infrared Thermometers (Rs. 20,300).",
          category: "INFO"
        },
        {
          id: "aud-5",
          timestamp: "2026-11-20T08:45:00",
          actor: "System",
          role: "system",
          action: "Encrypted Store Initialized",
          details: "Clinic database initialized with SHA-256 credential hashing.",
          category: "SECURITY"
        }
      ],
      patientDocuments: [],
      medicationReminders: {
        preferences: {
          patient: { enabled: false }
        },
        schedules: [
          {
            id: "rem-1",
            patientUsername: "patient",
            medicationName: "Tab Augmentin 625mg",
            dosage: "1 tab twice daily after meals",
            timeHHMM: "09:00",
            active: true,
            lastTriggeredDate: null,
            lastTakenDate: null
          },
          {
            id: "rem-2",
            patientUsername: "patient",
            medicationName: "Tab Augmentin 625mg",
            dosage: "1 tab evening dose after dinner",
            timeHHMM: "21:00",
            active: true,
            lastTriggeredDate: null,
            lastTakenDate: null
          },
          {
            id: "rem-3",
            patientUsername: "patient",
            medicationName: "Tab Panadol 500mg",
            dosage: "1 tab afternoon dose if needed",
            timeHHMM: "14:00",
            active: true,
            lastTriggeredDate: null,
            lastTakenDate: null
          }
        ]
      },
      bmiRecords: [
        {
          id: "bmi-seed-1",
          patientUsername: "patient",
          date: "2026-08-18",
          heightCm: 163,
          weightKg: 64.2,
          bmi: 24.2,
          createdAt: "2026-08-18T09:30:00"
        },
        {
          id: "bmi-seed-2",
          patientUsername: "patient",
          date: "2026-09-22",
          heightCm: 163,
          weightKg: 63.1,
          bmi: 23.7,
          createdAt: "2026-09-22T10:15:00"
        },
        {
          id: "bmi-seed-3",
          patientUsername: "patient",
          date: "2026-10-25",
          heightCm: 163,
          weightKg: 62.0,
          bmi: 23.3,
          createdAt: "2026-10-25T11:00:00"
        },
        {
          id: "bmi-seed-4",
          patientUsername: "patient",
          date: "2026-11-24",
          heightCm: 163,
          weightKg: 61.2,
          bmi: 23.0,
          createdAt: "2026-11-24T11:30:00"
        }
      ],
      pharmacySearchHistory: {
        patient: []
      },
      vitalsRecords: [
        {
          id: "vital-seed-1",
          patientUsername: "patient",
          date: "2026-08-20",
          time: "08:30",
          systolic: 126,
          diastolic: 84,
          heartRate: 78,
          note: "Morning baseline check",
          createdAt: "2026-08-20T08:30:00"
        },
        {
          id: "vital-seed-2",
          patientUsername: "patient",
          date: "2026-09-25",
          time: "09:00",
          systolic: 122,
          diastolic: 80,
          heartRate: 75,
          note: "Resting before breakfast",
          createdAt: "2026-09-25T09:00:00"
        },
        {
          id: "vital-seed-3",
          patientUsername: "patient",
          date: "2026-10-28",
          time: "08:45",
          systolic: 118,
          diastolic: 78,
          heartRate: 72,
          note: "Post-walk recovery",
          createdAt: "2026-10-28T08:45:00"
        },
        {
          id: "vital-seed-4",
          patientUsername: "patient",
          date: "2026-11-24",
          time: "11:15",
          systolic: 116,
          diastolic: 76,
          heartRate: 70,
          note: "Clinic visit check",
          createdAt: "2026-11-24T11:15:00"
        }
      ]
    };
  }

  var db = null;
  var currentUser = null;
  var activeSection = "";
  var cart = [];
  var filters = {
    ledgerType: "ALL",
    ledgerSearch: "",
    auditCategory: "ALL",
    auditSearch: "",
    doctorSearch: "",
    doctorSpecialty: "ALL",
    apptStatus: "ALL",
    apptSearch: "",
    storeSearch: "",
    storeCategory: "ALL",
    invFilter: "ALL",
    invSearch: ""
  };

  function safeReadStorage(key) {
    try {
      return window.localStorage.getItem(key);
    } catch (e) {
      return null;
    }
  }

  function safeWriteStorage(key, val) {
    try {
      window.localStorage.setItem(key, val);
      return true;
    } catch (e) {
      return false;
    }
  }

  function safeRemoveStorage(key) {
    try {
      window.localStorage.removeItem(key);
    } catch (e) {
      /* ignore storage errors in restricted environments */
    }
  }

  function ensureMedicationRemindersSchema(targetDb) {
    var d = targetDb || db;
    if (!d) return;
    if (!d.medicationReminders || typeof d.medicationReminders !== "object") {
      d.medicationReminders = { preferences: {}, schedules: [] };
    }
    if (!d.medicationReminders.preferences || typeof d.medicationReminders.preferences !== "object") {
      d.medicationReminders.preferences = {};
    }
    if (!Array.isArray(d.medicationReminders.schedules)) {
      d.medicationReminders.schedules = [];
    }
  }

  function ensureBmiRecordsSchema(targetDb) {
    var d = targetDb || db;
    if (!d) return;
    if (!Array.isArray(d.bmiRecords)) {
      d.bmiRecords = [];
    }
  }

  function ensurePharmacySearchHistorySchema(targetDb) {
    var d = targetDb || db;
    if (!d) return;
    if (!d.pharmacySearchHistory || typeof d.pharmacySearchHistory !== "object" || Array.isArray(d.pharmacySearchHistory)) {
      d.pharmacySearchHistory = {};
    }
  }

  function ensureVitalsRecordsSchema(targetDb) {
    var d = targetDb || db;
    if (!d) return;
    if (!Array.isArray(d.vitalsRecords)) {
      d.vitalsRecords = [];
    }
  }

  function loadDatabaseFromStorage() {
    var stored = safeReadStorage(STORAGE_KEY);
    if (stored) {
      try {
        var loaded = decryptDatabase(stored);
        ensureMedicationRemindersSchema(loaded);
        ensureBmiRecordsSchema(loaded);
        ensurePharmacySearchHistorySchema(loaded);
        ensureVitalsRecordsSchema(loaded);
        return loaded;
      } catch (err) {
        /* fallback cleanly if corrupted */
      }
    }
    var seed = createSeedDatabase();
    autoSaveDatabase(seed);
    return seed;
  }

  function autoSaveDatabase(targetDb) {
    var data = targetDb || db;
    if (!data) return;
    try {
      var encrypted = encryptDatabase(data);
      var saved = safeWriteStorage(STORAGE_KEY, encrypted);
      var indicator = document.getElementById("autosave-indicator");
      if (indicator) {
        indicator.textContent = saved
          ? "Encrypted auto-save synced at " + formatTimeOnly(new Date().toISOString())
          : "Session active (use Save .clinicdb to export)";
      }
    } catch (err) {
      /* ignore */
    }
  }

  function addAuditLog(actor, role, action, details, category) {
    db.auditLogs.unshift({
      id: "aud-" + Date.now() + "-" + Math.floor(Math.random() * 1000),
      timestamp: new Date().toISOString(),
      actor: actor || "System",
      role: role || "system",
      action: action,
      details: details,
      category: category || "INFO"
    });
    if (db.auditLogs.length > 300) {
      db.auditLogs.length = 300;
    }
  }

  function addTransaction(type, description, amount, actor) {
    db.transactions.unshift({
      id: "txn-" + Date.now() + "-" + Math.floor(Math.random() * 1000),
      type: type,
      description: description,
      amount: Math.round(Number(amount) || 0),
      actor: actor || (currentUser ? currentUser.fullName : "System"),
      timestamp: new Date().toISOString()
    });
  }

  /* =========================================================
     3. FORMATTING & SAFE HELPERS
     ========================================================= */
  function escapeHtml(str) {
    if (str === null || str === undefined) return "";
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }

  function formatRs(amount) {
    var num = Math.round(Number(amount) || 0);
    var sign = num < 0 ? "-" : "";
    return sign + "Rs. " + Math.abs(num).toLocaleString("en-US");
  }

  function formatDateTime(iso) {
    if (!iso) return "—";
    var d = new Date(iso);
    if (isNaN(d.getTime())) return escapeHtml(iso);
    return d.toLocaleString("en-PK", {
      year: "numeric",
      month: "short",
      day: "2-digit",
      hour: "2-digit",
      minute: "2-digit"
    });
  }

  function formatTimeOnly(iso) {
    var d = new Date(iso);
    if (isNaN(d.getTime())) return "";
    return d.toLocaleTimeString("en-PK", { hour: "2-digit", minute: "2-digit", second: "2-digit" });
  }

  function getDiscountRateForUser(user) {
    return user && user.role === "patient" ? 0.1 : 0;
  }

  function showToast(message, variant) {
    var container = document.getElementById("toast-container");
    if (!container) return;
    var el = document.createElement("div");
    el.className = "toast" + (variant ? " toast-" + variant : "");
    el.textContent = message;
    container.appendChild(el);
    window.setTimeout(function () {
      if (el.parentNode) {
        el.parentNode.removeChild(el);
      }
    }, 3600);
  }

  function openModal(id) {
    var modal = document.getElementById(id);
    if (modal) {
      modal.classList.remove("hidden");
    }
  }

  function closeModal(id) {
    var modal = document.getElementById(id);
    if (modal) {
      modal.classList.add("hidden");
    }
  }

  /* =========================================================
     4. AUTHENTICATION, DEMO LOGIN & REGISTRATION
     ========================================================= */
  var ROLE_NAV_CONFIG = {
    admin: [
      { id: "admin-analytics", label: "Financial Analytics" },
      { id: "doctors", label: "Doctors Directory" },
      { id: "appointments", label: "Appointments" },
      { id: "inventory", label: "Pharmacy Inventory" },
      { id: "audit-logs", label: "Audit Logs" },
      { id: "clinic-branding", label: "Clinic Branding" }
    ],
    doctor: [
      { id: "appointments", label: "Appointments & E-Rx" },
      { id: "doctors", label: "Doctors Directory" }
    ],
    pharmacist: [
      { id: "inventory", label: "Supplier & Inventory" },
      { id: "doctors", label: "Doctors Directory" }
    ],
    patient: [
      { id: "appointments", label: "Book & My Visits" },
      { id: "patient-health", label: "Health Trends" },
      { id: "pharmacy-store", label: "Online Pharmacy" },
      { id: "doctors", label: "Doctors Directory" }
    ],
    guest: [
      { id: "appointments", label: "Book Consultation" },
      { id: "patient-health", label: "Health Trends" },
      { id: "pharmacy-store", label: "Online Pharmacy" },
      { id: "doctors", label: "Doctors Directory" }
    ]
  };

  function loginSuccess(user, methodLabel) {
    currentUser = {
      id: user.id,
      username: user.username,
      role: user.role,
      fullName: user.fullName,
      phone: user.phone || "",
      dob: user.dob || "",
      gender: user.gender || "",
      doctorId: user.doctorId || null
    };
    cart = [];
    safeWriteStorage(SESSION_KEY, JSON.stringify(currentUser));
    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "User Login",
      "Signed in via " + methodLabel + " (" + currentUser.username + ").",
      "SECURITY"
    );
    autoSaveDatabase();

    document.getElementById("auth-view").classList.add("hidden");
    document.getElementById("portal-view").classList.remove("hidden");

    var navItems = ROLE_NAV_CONFIG[currentUser.role] || ROLE_NAV_CONFIG.guest;
    activeSection = navItems[0].id;
    activeDueReminders = [];
    dbBackupToastNotifiedThisSession = false;
    renderPortalChrome();
    switchSection(activeSection);
    startMedicationReminderTicker();
    startDatabaseBackupChecker(1200);
    showToast("Signed in as " + currentUser.fullName, "success");
  }

  function handleSignInSubmit(e) {
    e.preventDefault();
    var username = document.getElementById("signin-username").value.trim().toLowerCase();
    var password = document.getElementById("signin-password").value;
    var errBox = document.getElementById("signin-error");
    errBox.classList.add("hidden");

    if (!username || !password) {
      errBox.textContent = "Please enter both username and password.";
      errBox.classList.remove("hidden");
      return;
    }

    var hash = sha256(password);
    var matched = null;
    for (var i = 0; i < db.users.length; i++) {
      if (db.users[i].username.toLowerCase() === username && db.users[i].passwordHash === hash) {
        matched = db.users[i];
        break;
      }
    }

    if (!matched) {
      addAuditLog(username, "unknown", "Failed Login Attempt", "Invalid username or password hash mismatch.", "WARNING");
      autoSaveDatabase();
      errBox.textContent = "Invalid username or password. Try one of the Quick Demo buttons.";
      errBox.classList.remove("hidden");
      return;
    }

    document.getElementById("signin-form").reset();
    loginSuccess(matched, "Credentials (SHA-256)");
  }

  function handleRegisterSubmit(e) {
    e.preventDefault();
    var fullName = document.getElementById("reg-fullname").value.trim();
    var username = document.getElementById("reg-username").value.trim().toLowerCase();
    var phone = document.getElementById("reg-phone").value.trim();
    var dob = document.getElementById("reg-dob").value;
    var gender = document.getElementById("reg-gender").value;
    var password = document.getElementById("reg-password").value;
    var confirm = document.getElementById("reg-confirm").value;
    var errBox = document.getElementById("register-error");
    errBox.classList.add("hidden");

    if (!fullName || !username || !phone || !dob || !gender || !password) {
      errBox.textContent = "All registration fields (including Date of Birth and Gender) are required.";
      errBox.classList.remove("hidden");
      return;
    }
    var ageCheck = calculateAgeFromDob(dob);
    if (ageCheck === null) {
      errBox.textContent = "Please enter a valid Date of Birth that is not in the future.";
      errBox.classList.remove("hidden");
      return;
    }
    if (!/^[a-z0-9_.-]{3,24}$/.test(username)) {
      errBox.textContent = "Username must be 3–24 characters (letters, numbers, _, ., -).";
      errBox.classList.remove("hidden");
      return;
    }
    if (password.length < 4) {
      errBox.textContent = "Password must be at least 4 characters.";
      errBox.classList.remove("hidden");
      return;
    }
    if (password !== confirm) {
      errBox.textContent = "Passwords do not match.";
      errBox.classList.remove("hidden");
      return;
    }

    for (var i = 0; i < db.users.length; i++) {
      if (db.users[i].username.toLowerCase() === username) {
        errBox.textContent = "Username '" + username + "' is already taken.";
        errBox.classList.remove("hidden");
        return;
      }
    }

    var newUser = {
      id: "u-pat-" + Date.now(),
      username: username,
      passwordHash: sha256(password),
      role: "patient",
      fullName: fullName,
      phone: phone,
      dob: dob,
      gender: gender
    };
    db.users.push(newUser);
    addAuditLog(
      fullName,
      "patient",
      "Patient Registered",
      "New patient account '" + username + "' created (" + gender + ", DOB " + dob + ").",
      "SECURITY"
    );
    autoSaveDatabase();
    document.getElementById("register-form").reset();
    loginSuccess(newUser, "New Patient Registration");
  }

  function handleQuickDemoLogin(role) {
	if (role === "admin") {
      showToast("Please enter your Admin username and password.", "error");
      return;
    }
    if (role === "guest") {
      loginSuccess(
        {
          id: "u-guest-" + Date.now(),
          username: "guest",
          role: "guest",
          fullName: "Guest Patient",
          phone: ""
        },
        "Guest Access"
      );
      return;
    }
    var targetUser = null;
    for (var i = 0; i < db.users.length; i++) {
      if (db.users[i].role === role) {
        targetUser = db.users[i];
        break;
      }
    }
    if (targetUser) {
      loginSuccess(targetUser, "One-Click Demo Login");
    } else {
      showToast("No demo account found for role: " + role, "error");
    }
  }

  function handleSignOut() {
    stopCameraStream();
    stopMedicationReminderTicker();
    stopDatabaseBackupChecker();
    activeDueReminders = [];
    exportReminderDismissed = false;
    dbBackupToastNotifiedThisSession = false;
    renderMedicationReminderAlerts();
    if (currentUser) {
      addAuditLog(currentUser.fullName, currentUser.role, "User Sign Out", "Session closed.", "SECURITY");
      autoSaveDatabase();
    }
    currentUser = null;
    cart = [];
    var bookingForm = document.getElementById("booking-form");
    if (bookingForm) bookingForm.reset();
    safeRemoveStorage(SESSION_KEY);
    document.getElementById("portal-view").classList.add("hidden");
    document.getElementById("auth-view").classList.remove("hidden");
    showToast("Signed out safely.", "success");
  }

  /* =========================================================
     5. PORTAL NAVIGATION & CHROME
     ========================================================= */
  function renderPortalChrome() {
    if (!currentUser) return;
    var roleLabels = {
      admin: "Administrator",
      doctor: "Specialist Doctor",
      pharmacist: "Chief Pharmacist",
      patient: "Registered Patient",
      guest: "Guest Patient"
    };

    document.getElementById("current-user-name").textContent = currentUser.fullName;
    document.getElementById("current-user-role").textContent = roleLabels[currentUser.role] || currentUser.role;

    var discountEl = document.getElementById("discount-status-text");
    if (currentUser.role === "patient") {
      discountEl.textContent = "10% Registered Member Discount Active";
      discountEl.className = "identity-meta text-success";
    } else if (currentUser.role === "guest") {
      discountEl.textContent = "0% Guest Rate (Register for 10% Member Discount)";
      discountEl.className = "identity-meta text-warning";
    } else {
      discountEl.textContent = "Clinic ICT Staff Workspace";
      discountEl.className = "identity-meta";
    }

    var navEl = document.getElementById("portal-nav");
    var items = ROLE_NAV_CONFIG[currentUser.role] || [];
    navEl.innerHTML = items
      .map(function (item) {
        return (
          '<button type="button" class="nav-link' +
          (item.id === activeSection ? " is-active" : "") +
          '" data-nav-section="' +
          escapeHtml(item.id) +
          '">' +
          escapeHtml(item.label) +
          "</button>"
        );
      })
      .join("");

    renderMedicationReminderAlerts();
    renderDbExportReminder();
  }

  function switchSection(sectionId) {
    activeSection = sectionId;
    var navButtons = document.querySelectorAll("#portal-nav .nav-link");
    for (var i = 0; i < navButtons.length; i++) {
      navButtons[i].classList.toggle("is-active", navButtons[i].getAttribute("data-nav-section") === sectionId);
    }

    var allSections = document.querySelectorAll(".portal-section");
    for (var j = 0; j < allSections.length; j++) {
      allSections[j].classList.add("hidden");
    }

    var target = document.getElementById("section-" + sectionId);
    if (target) {
      target.classList.remove("hidden");
    }

    if (sectionId !== "clinic-branding") {
      applyBrandTheme(getBrandColor());
    }

    if (sectionId === "admin-analytics") {
      renderAdminAnalytics();
    } else if (sectionId === "audit-logs") {
      renderAuditLogs();
    } else if (sectionId === "doctors") {
      renderDoctorsDirectory();
    } else if (sectionId === "appointments") {
      renderAppointmentsSection();
    } else if (sectionId === "patient-health") {
      renderPatientHealthAnalytics();
    } else if (sectionId === "pharmacy-store") {
      renderPharmacyStore();
    } else if (sectionId === "inventory") {
      renderInventoryPortal();
    } else if (sectionId === "clinic-branding") {
      renderClinicBrandingPanel();
    }
  }

  /* =========================================================
     6. EXTERNAL .clinicdb EXPORT & IMPORT
     ========================================================= */
  function getLastManualDbExportTimestamp() {
    var candidate = null;
    if (db && db.settings && db.settings.lastManualDbExportAt) {
      candidate = db.settings.lastManualDbExportAt;
    } else {
      candidate = safeReadStorage(LAST_EXPORT_KEY);
    }
    if (!candidate && db && Array.isArray(db.auditLogs) && db.auditLogs.length > 0) {
      candidate = db.auditLogs[db.auditLogs.length - 1].timestamp;
    }
    if (!candidate) return NaN;
    return new Date(candidate).getTime();
  }

  function getDatabaseBackupStatus() {
    var lastMs = getLastManualDbExportTimestamp();
    var thresholdMs = DB_EXPORT_REMINDER_DAYS * 24 * 60 * 60 * 1000;
    var elapsedMs = isNaN(lastMs) ? Infinity : Date.now() - lastMs;
    var isOverdue = elapsedMs > thresholdMs;
    var daysElapsed = isNaN(lastMs) ? null : Math.floor(elapsedMs / (24 * 60 * 60 * 1000));
    return {
      lastMs: lastMs,
      elapsedMs: elapsedMs,
      isOverdue: isOverdue,
      daysElapsed: daysElapsed
    };
  }

  function renderDbExportReminder() {
    var promptEl = document.getElementById("db-export-reminder-prompt");
    var textEl = document.getElementById("db-export-reminder-text");
    var saveBtn = document.getElementById("btn-save-db");
    if (!promptEl || !textEl) return;

    if (!currentUser || exportReminderDismissed) {
      promptEl.classList.add("hidden");
      if (saveBtn) saveBtn.classList.remove("btn-backup-due");
      return;
    }

    var status = getDatabaseBackupStatus();
    if (status.isOverdue) {
      textEl.textContent =
        status.daysElapsed === null
          ? "Backup reminder: No manual .clinicdb export yet"
          : "Backup reminder: " + status.daysElapsed + "d since last .clinicdb export";
      promptEl.classList.remove("hidden");
      if (saveBtn) saveBtn.classList.add("btn-backup-due");
    } else {
      promptEl.classList.add("hidden");
      if (saveBtn) saveBtn.classList.remove("btn-backup-due");
    }
  }

  function checkDatabaseBackupFreshness(delayToastMs) {
    if (!currentUser) return;
    renderDbExportReminder();

    var status = getDatabaseBackupStatus();
    if (!status.isOverdue || exportReminderDismissed || dbBackupToastNotifiedThisSession) {
      return;
    }

    dbBackupToastNotifiedThisSession = true;
    var toastMsg =
      status.daysElapsed === null
        ? "Data Safety Reminder: No .clinicdb backup has been exported yet. Click 'Save Encrypted Database File (.clinicdb)' to back up your clinic records."
        : "Data Safety Reminder: " +
          status.daysElapsed +
          " days since your last .clinicdb backup. Export a fresh encrypted snapshot to keep local data safe.";

    if (dbBackupToastTimeoutId !== null) {
      window.clearTimeout(dbBackupToastTimeoutId);
      dbBackupToastTimeoutId = null;
    }

    if (delayToastMs && delayToastMs > 0) {
      dbBackupToastTimeoutId = window.setTimeout(function () {
        dbBackupToastTimeoutId = null;
        if (currentUser && !exportReminderDismissed && getDatabaseBackupStatus().isOverdue) {
          showToast(toastMsg, "warning");
        }
      }, delayToastMs);
    } else {
      showToast(toastMsg, "warning");
    }
  }

  function startDatabaseBackupChecker(initialDelayMs) {
    stopDatabaseBackupChecker();
    if (!currentUser) return;
    checkDatabaseBackupFreshness(initialDelayMs || 0);
    dbBackupCheckTimerId = window.setInterval(function () {
      checkDatabaseBackupFreshness(0);
    }, DB_BACKUP_CHECK_INTERVAL_MS);
  }

  function stopDatabaseBackupChecker() {
    if (dbBackupCheckTimerId !== null) {
      window.clearInterval(dbBackupCheckTimerId);
      dbBackupCheckTimerId = null;
    }
    if (dbBackupToastTimeoutId !== null) {
      window.clearTimeout(dbBackupToastTimeoutId);
      dbBackupToastTimeoutId = null;
    }
  }

  function exportClinicDbFile() {
    try {
      var nowIso = new Date().toISOString();
      if (!db.settings || typeof db.settings !== "object") {
        db.settings = { brandColor: DEFAULT_BRAND_COLOR };
      }
      db.settings.lastManualDbExportAt = nowIso;
      safeWriteStorage(LAST_EXPORT_KEY, nowIso);
      exportReminderDismissed = false;
      dbBackupToastNotifiedThisSession = false;

      addAuditLog(
        currentUser ? currentUser.fullName : "Operator",
        currentUser ? currentUser.role : "system",
        "Database Exported",
        "Exported encrypted .clinicdb snapshot to local filesystem.",
        "SECURITY"
      );
      autoSaveDatabase();
      var encrypted = encryptDatabase(db);
      var blob = new Blob([encrypted], { type: "application/octet-stream" });
      var url = URL.createObjectURL(blob);
      var a = document.createElement("a");
      var dateStamp = nowIso.slice(0, 10);
      a.href = url;
      a.download = "margalla-medhub-" + dateStamp + ".clinicdb";
      document.body.appendChild(a);
      a.click();
      document.body.removeChild(a);
      window.setTimeout(function () {
        URL.revokeObjectURL(url);
      }, 1000);
      renderDbExportReminder();
      showToast("Encrypted .clinicdb file saved to your computer.", "success");
      if (activeSection === "audit-logs") renderAuditLogs();
    } catch (err) {
      showToast("Failed to export database: " + err.message, "error");
    }
  }

  function triggerLoadClinicDb() {
    var fileInput = document.getElementById("clinicdb-file-input");
    if (fileInput) {
      fileInput.value = "";
      fileInput.click();
    }
  }

  function handleClinicDbFileSelected(e) {
    var file = e.target.files && e.target.files[0];
    if (!file) return;
    var reader = new FileReader();
    reader.onload = function (ev) {
      try {
        var content = ev.target.result;
        var loadedDb = decryptDatabase(content);
        db = loadedDb;
        if (!db.settings) {
          db.settings = { brandColor: DEFAULT_BRAND_COLOR };
        }
        if (!Array.isArray(db.patientDocuments)) {
          db.patientDocuments = [];
        }
        ensureMedicationRemindersSchema(db);
        ensureBmiRecordsSchema(db);
        ensurePharmacySearchHistorySchema(db);
        ensureVitalsRecordsSchema(db);
        applyBrandTheme(getBrandColor());
        addAuditLog(
          currentUser ? currentUser.fullName : "Operator",
          currentUser ? currentUser.role : "system",
          "Database Restored",
          "Loaded encrypted database file '" + file.name + "'.",
          "SECURITY"
        );
        autoSaveDatabase();
        if (currentUser) {
          dbBackupToastNotifiedThisSession = false;
          renderPortalChrome();
          switchSection(activeSection);
          checkDatabaseBackupFreshness(600);
        }
        showToast("Database restored successfully from " + file.name, "success");
      } catch (err) {
        showToast("Could not load .clinicdb file: " + err.message, "error");
      }
    };
    reader.onerror = function () {
      showToast("Error reading selected file.", "error");
    };
    reader.readAsText(file);
  }

  /* =========================================================
     7. ADMIN ANALYTICS, HTML5 CANVAS CHART & AUDIT LOGS
     ========================================================= */
  function calculateFinancialSummary() {
    var totalIncome = 0;
    var incomeCount = 0;
    var totalPurchase = 0;
    var purchaseCount = 0;

    for (var i = 0; i < db.transactions.length; i++) {
      var t = db.transactions[i];
      if (t.type === "SALE") {
        totalIncome += Number(t.amount) || 0;
        incomeCount++;
      } else if (t.type === "PURCHASE") {
        totalPurchase += Number(t.amount) || 0;
        purchaseCount++;
      }
    }

    var registeredPatients = 0;
    for (var u = 0; u < db.users.length; u++) {
      if (db.users[u].role === "patient") {
        registeredPatients++;
      }
    }

    return {
      totalIncome: totalIncome,
      incomeCount: incomeCount,
      totalPurchase: totalPurchase,
      purchaseCount: purchaseCount,
      netProfit: totalIncome - totalPurchase,
      registeredPatients: registeredPatients
    };
  }

  function renderAdminAnalytics() {
    var summary = calculateFinancialSummary();
    document.getElementById("kpi-income").textContent = formatRs(summary.totalIncome);
    document.getElementById("kpi-income-count").textContent = summary.incomeCount + " sales entries";
    document.getElementById("kpi-expenses").textContent = formatRs(summary.totalPurchase);
    document.getElementById("kpi-expense-count").textContent = summary.purchaseCount + " purchase orders";

    var netEl = document.getElementById("kpi-net");
    var netStateEl = document.getElementById("kpi-net-state");
    netEl.textContent = formatRs(summary.netProfit);
    if (summary.netProfit > 0) {
      netEl.className = "kpi-value tabular-nums text-success";
      netStateEl.textContent = "Net Operating Profit";
    } else if (summary.netProfit < 0) {
      netEl.className = "kpi-value tabular-nums text-danger";
      netStateEl.textContent = "Net Operating Loss";
    } else {
      netEl.className = "kpi-value tabular-nums";
      netStateEl.textContent = "Break-even";
    }

    document.getElementById("kpi-patients").textContent = String(summary.registeredPatients);
    document.getElementById("kpi-appointments-count").textContent =
      db.appointments.length + " appointments logged";

    drawProfitLossCanvas(summary);
    renderLedgerTable();
  }

  function drawProfitLossCanvas(summary) {
    var canvas = document.getElementById("profit-loss-canvas");
    if (!canvas || !canvas.getContext) return;
    var wrapper = canvas.parentElement;
    var width = wrapper ? wrapper.clientWidth : 760;
    var height = wrapper ? wrapper.clientHeight : 300;
    if (width <= 0) width = 760;
    if (height <= 0) height = 300;

    var dpr = window.devicePixelRatio || 1;
    canvas.width = Math.floor(width * dpr);
    canvas.height = Math.floor(height * dpr);
    var ctx = canvas.getContext("2d");
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, width, height);

    var padLeft = 78;
    var padRight = 28;
    var padTop = 34;
    var padBottom = 46;
    var chartW = Math.max(120, width - padLeft - padRight);
    var chartH = Math.max(100, height - padTop - padBottom);

    var bars = [
      { label: "Sales Income", value: summary.totalIncome, color: getBrandColor() },
      { label: "Stock Purchase Costs", value: summary.totalPurchase, color: "#d97706" },
      {
        label: summary.netProfit >= 0 ? "Net Profit" : "Net Loss",
        value: summary.netProfit,
        color: summary.netProfit >= 0 ? "#1d4ed8" : "#b91c1c"
      }
    ];

    var maxAbs = 1000;
    for (var i = 0; i < bars.length; i++) {
      var absVal = Math.abs(bars[i].value);
      if (absVal > maxAbs) maxAbs = absVal;
    }
    var minVal = summary.netProfit < 0 ? summary.netProfit * 1.18 : 0;
    var maxVal = maxAbs * 1.18;
    var span = Math.max(1, maxVal - minVal);

    function yForValue(v) {
      return padTop + ((maxVal - v) / span) * chartH;
    }

    var zeroY = yForValue(0);

    // Gridlines & Y-axis labels
    var steps = 4;
    ctx.font = '12px "IBM Plex Mono", Consolas, monospace';
    ctx.textAlign = "right";
    ctx.textBaseline = "middle";
    for (var s = 0; s <= steps; s++) {
      var gridVal = minVal + (span * s) / steps;
      var gy = yForValue(gridVal);
      ctx.strokeStyle = "#e2e8f0";
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(padLeft, gy);
      ctx.lineTo(padLeft + chartW, gy);
      ctx.stroke();

      ctx.fillStyle = "#64748b";
      ctx.fillText(Math.round(gridVal).toLocaleString("en-US"), padLeft - 10, gy);
    }

    // Zero baseline
    ctx.strokeStyle = "#94a3b8";
    ctx.lineWidth = 1.5;
    ctx.beginPath();
    ctx.moveTo(padLeft, zeroY);
    ctx.lineTo(padLeft + chartW, zeroY);
    ctx.stroke();

    // Bars
    var slotWidth = chartW / bars.length;
    var barWidth = Math.min(96, slotWidth * 0.48);

    for (var b = 0; b < bars.length; b++) {
      var item = bars[b];
      var centerX = padLeft + slotWidth * b + slotWidth / 2;
      var barX = centerX - barWidth / 2;
      var valY = yForValue(item.value);
      var barTop = Math.min(zeroY, valY);
      var barH = Math.max(2, Math.abs(zeroY - valY));

      ctx.fillStyle = item.color;
      ctx.beginPath();
      if (ctx.roundRect) {
        var r = 6;
        if (item.value >= 0) {
          ctx.roundRect(barX, barTop, barWidth, barH, [r, r, 0, 0]);
        } else {
          ctx.roundRect(barX, barTop, barWidth, barH, [0, 0, r, r]);
        }
      } else {
        ctx.rect(barX, barTop, barWidth, barH);
      }
      ctx.fill();

      // Value label above/below bar
      ctx.fillStyle = "#0f172a";
      ctx.font = '600 12.5px "IBM Plex Mono", Consolas, monospace';
      ctx.textAlign = "center";
      if (item.value >= 0) {
        ctx.textBaseline = "bottom";
        ctx.fillText(formatRs(item.value), centerX, barTop - 6);
      } else {
        ctx.textBaseline = "top";
        ctx.fillText(formatRs(item.value), centerX, barTop + barH + 6);
      }

      // X-axis label
      ctx.fillStyle = "#475569";
      ctx.font = '600 13px "Segoe UI", system-ui, sans-serif';
      ctx.textBaseline = "top";
      ctx.fillText(item.label, centerX, padTop + chartH + 14);
    }
  }

  function renderLedgerTable() {
    var tbody = document.getElementById("ledger-tbody");
    if (!tbody) return;
    var q = filters.ledgerSearch.toLowerCase();
    var filtered = db.transactions.filter(function (t) {
      if (filters.ledgerType !== "ALL" && t.type !== filters.ledgerType) return false;
      if (q) {
        var hay = (t.description + " " + t.actor + " " + t.type).toLowerCase();
        if (hay.indexOf(q) === -1) return false;
      }
      return true;
    });

    if (filtered.length === 0) {
      tbody.innerHTML =
        '<tr><td colspan="5"><div class="empty-state">No financial transactions match the current filter.</div></td></tr>';
      return;
    }

    tbody.innerHTML = filtered
      .map(function (t) {
        var isSale = t.type === "SALE";
        var statusClass = isSale ? "status-success" : "status-warning";
        var typeLabel = isSale ? "SALE (Income)" : "PURCHASE (Cost)";
        var amountPrefix = isSale ? "+ " : "- ";
        var amountClass = isSale ? "text-success" : "text-warning";

        return (
          "<tr>" +
          '<td class="tabular-nums">' +
          escapeHtml(formatDateTime(t.timestamp)) +
          "</td>" +
          '<td><span class="status-label ' +
          statusClass +
          '">' +
          typeLabel +
          "</span></td>" +
          "<td>" +
          escapeHtml(t.description) +
          "</td>" +
          "<td>" +
          escapeHtml(t.actor) +
          "</td>" +
          '<td class="text-right mono tabular-nums ' +
          amountClass +
          '">' +
          amountPrefix +
          escapeHtml(formatRs(t.amount)) +
          "</td>" +
          "</tr>"
        );
      })
      .join("");
  }

  function renderAuditLogs() {
    var tbody = document.getElementById("audit-tbody");
    if (!tbody) return;
    var q = filters.auditSearch.toLowerCase();
    var filtered = db.auditLogs.filter(function (log) {
      if (filters.auditCategory !== "ALL" && log.category !== filters.auditCategory) return false;
      if (q) {
        var hay = (log.actor + " " + log.role + " " + log.action + " " + log.details).toLowerCase();
        if (hay.indexOf(q) === -1) return false;
      }
      return true;
    });

    if (filtered.length === 0) {
      tbody.innerHTML =
        '<tr><td colspan="6"><div class="empty-state">No security or audit records match the current filter.</div></td></tr>';
      return;
    }

    tbody.innerHTML = filtered
      .map(function (log) {
        var catClass =
          log.category === "WARNING"
            ? "status-danger"
            : log.category === "SECURITY"
            ? "status-neutral"
            : "status-success";
        return (
          "<tr>" +
          '<td class="tabular-nums">' +
          escapeHtml(formatDateTime(log.timestamp)) +
          "</td>" +
          "<td><strong>" +
          escapeHtml(log.actor) +
          "</strong></td>" +
          "<td>" +
          escapeHtml(log.role) +
          "</td>" +
          "<td>" +
          escapeHtml(log.action) +
          "</td>" +
          "<td>" +
          escapeHtml(log.details) +
          "</td>" +
          '<td><span class="status-label ' +
          catClass +
          '">' +
          escapeHtml(log.category) +
          "</span></td>" +
          "</tr>"
        );
      })
      .join("");
  }

  /* =========================================================
     8. DOCTORS DIRECTORY & MANAGEMENT
     ========================================================= */
  function renderDoctorsDirectory() {
    var canManage = currentUser && (currentUser.role === "admin" || currentUser.role === "doctor");
    var addBtn = document.getElementById("btn-add-doctor");
    addBtn.classList.toggle("hidden", !canManage);

    var specFilter = document.getElementById("doctor-specialty-filter");
    var specialties = {};
    for (var i = 0; i < db.doctors.length; i++) {
      specialties[db.doctors[i].specialty] = true;
    }
    var currentSpec = filters.doctorSpecialty;
    var specOptions = ['<option value="ALL">All Specialties</option>'];
    Object.keys(specialties)
      .sort()
      .forEach(function (sp) {
        specOptions.push(
          '<option value="' +
            escapeHtml(sp) +
            '"' +
            (currentSpec === sp ? " selected" : "") +
            ">" +
            escapeHtml(sp) +
            "</option>"
        );
      });
    specFilter.innerHTML = specOptions.join("");

    var q = filters.doctorSearch.toLowerCase();
    var list = db.doctors.filter(function (doc) {
      if (currentSpec !== "ALL" && doc.specialty !== currentSpec) return false;
      if (q) {
        var hay = (doc.name + " " + doc.degree + " " + doc.specialty).toLowerCase();
        if (hay.indexOf(q) === -1) return false;
      }
      return true;
    });

    var grid = document.getElementById("doctors-grid");
    if (list.length === 0) {
      grid.innerHTML = '<div class="empty-state">No specialist doctors found matching your search.</div>';
      return;
    }

    var discountRate = getDiscountRateForUser(currentUser);
    var isPatientOrGuest = currentUser && (currentUser.role === "patient" || currentUser.role === "guest");

    grid.innerHTML = list
      .map(function (doc) {
        var discountedFee = Math.round(doc.fee * (1 - discountRate));
        var feeHtml =
          discountRate > 0
            ? '<span class="fee-strike tabular-nums">' +
              escapeHtml(formatRs(doc.fee)) +
              '</span><span class="fee-amount tabular-nums text-success">' +
              escapeHtml(formatRs(discountedFee)) +
              "</span>"
            : '<span class="fee-amount tabular-nums">' + escapeHtml(formatRs(doc.fee)) + "</span>";

        var actionButtons = "";
        if (canManage) {
          actionButtons +=
            '<button type="button" class="btn btn-outline btn-sm" data-edit-doctor="' +
            escapeHtml(doc.id) +
            '">Edit</button>' +
            '<button type="button" class="btn btn-danger-outline btn-sm" data-delete-doctor="' +
            escapeHtml(doc.id) +
            '">Remove</button>';
        }
        if (isPatientOrGuest) {
          actionButtons +=
            '<button type="button" class="btn btn-primary btn-sm" data-book-doctor="' +
            escapeHtml(doc.id) +
            '" aria-label="Quick Book consultation with ' +
            escapeHtml(doc.name) +
            '">Quick Book</button>';
        }

        return (
          '<article class="doctor-card">' +
          '<div class="doctor-card-top">' +
          '<span class="doctor-specialty-kicker">' +
          escapeHtml(doc.specialty) +
          "</span>" +
          '<h3 class="doctor-name">' +
          escapeHtml(doc.name) +
          "</h3>" +
          '<p class="doctor-meta-line">' +
          escapeHtml(doc.degree) +
          "</p>" +
          '<p class="doctor-meta-line tabular-nums">' +
          escapeHtml(String(doc.experience)) +
          " years clinical experience</p>" +
          "</div>" +
          '<div class="doctor-card-footer">' +
          '<div class="fee-block">' +
          '<span class="fee-label">' +
          (discountRate > 0 ? "Member Fee (10% Off)" : "Consultation Fee") +
          "</span>" +
          "<div>" +
          feeHtml +
          "</div>" +
          "</div>" +
          '<div class="card-btn-row">' +
          actionButtons +
          "</div>" +
          "</div>" +
          "</article>"
        );
      })
      .join("");
  }

  function openDoctorModal(doctorId) {
    var titleEl = document.getElementById("modal-doctor-title");
    var form = document.getElementById("doctor-form");
    form.reset();
    document.getElementById("doc-id").value = "";

    if (doctorId) {
      var doc = findById(db.doctors, doctorId);
      if (!doc) return;
      titleEl.textContent = "Edit Specialist Doctor";
      document.getElementById("doc-id").value = doc.id;
      document.getElementById("doc-name").value = doc.name;
      document.getElementById("doc-degree").value = doc.degree;
      document.getElementById("doc-specialty").value = doc.specialty;
      document.getElementById("doc-experience").value = doc.experience;
      document.getElementById("doc-fee").value = doc.fee;
    } else {
      titleEl.textContent = "Add Specialist Doctor";
    }
    openModal("modal-doctor");
  }

  function handleDoctorFormSubmit(e) {
    e.preventDefault();
    var id = document.getElementById("doc-id").value;
    var name = document.getElementById("doc-name").value.trim();
    var degree = document.getElementById("doc-degree").value.trim();
    var specialty = document.getElementById("doc-specialty").value.trim();
    var experience = Math.max(0, parseInt(document.getElementById("doc-experience").value, 10) || 0);
    var fee = Math.max(100, parseInt(document.getElementById("doc-fee").value, 10) || 0);

    if (!name || !degree || !specialty) {
      showToast("Please complete Name, Medical Degree, and Specialty.", "error");
      return;
    }

    if (id) {
      var existing = findById(db.doctors, id);
      if (existing) {
        existing.name = name;
        existing.degree = degree;
        existing.specialty = specialty;
        existing.experience = experience;
        existing.fee = fee;
        addAuditLog(currentUser.fullName, currentUser.role, "Doctor Updated", "Updated specialist profile for " + name + ".", "INFO");
        showToast("Specialist profile updated.", "success");
      }
    } else {
      db.doctors.push({
        id: "doc-" + Date.now(),
        name: name,
        degree: degree,
        specialty: specialty,
        experience: experience,
        fee: fee
      });
      addAuditLog(currentUser.fullName, currentUser.role, "Doctor Added", "Added specialist " + name + " (" + specialty + ").", "INFO");
      showToast("Specialist doctor added to directory.", "success");
    }

    autoSaveDatabase();
    closeModal("modal-doctor");
    renderDoctorsDirectory();
  }

  function deleteDoctor(doctorId) {
    var idx = -1;
    for (var i = 0; i < db.doctors.length; i++) {
      if (db.doctors[i].id === doctorId) {
        idx = i;
        break;
      }
    }
    if (idx === -1) return;
    var removed = db.doctors.splice(idx, 1)[0];
    addAuditLog(currentUser.fullName, currentUser.role, "Doctor Removed", "Removed specialist " + removed.name + ".", "WARNING");
    autoSaveDatabase();
    renderDoctorsDirectory();
    showToast("Removed " + removed.name + " from directory.", "warning");
  }

  /* =========================================================
     9. APPOINTMENTS, BOOKING (10% MEMBER DISCOUNT) & E-RX
     ========================================================= */
  function toLocalDateKey(dateObj) {
    var y = dateObj.getFullYear();
    var m = dateObj.getMonth() + 1;
    var d = dateObj.getDate();
    return y + "-" + (m < 10 ? "0" : "") + m + "-" + (d < 10 ? "0" : "") + d;
  }

  function parseDateKey(dateStr) {
    if (!dateStr || typeof dateStr !== "string") return null;
    var parts = dateStr.split("-");
    if (parts.length !== 3) return null;
    var y = parseInt(parts[0], 10);
    var m = parseInt(parts[1], 10) - 1;
    var d = parseInt(parts[2], 10);
    var dt = new Date(y, m, d);
    if (isNaN(dt.getTime())) return null;
    return dt;
  }

  function formatHumanDate(dateStr) {
    var dt = parseDateKey(dateStr);
    if (!dt) return escapeHtml(dateStr || "");
    return dt.toLocaleDateString("en-US", {
      weekday: "long",
      year: "numeric",
      month: "short",
      day: "numeric"
    });
  }

  var initialToday = new Date();
  var calendarState = {
    year: initialToday.getFullYear(),
    month: initialToday.getMonth(),
    selectedDate: toLocalDateKey(initialToday)
  };

  function getScopedAppointments() {
    var q = filters.apptSearch.toLowerCase();
    return db.appointments.filter(function (appt) {
      if (currentUser.role === "patient" && appt.patientUsername !== currentUser.username) return false;
      if (currentUser.role === "guest" && appt.patientUsername !== currentUser.username) return false;
      if (filters.apptStatus !== "ALL" && appt.status !== filters.apptStatus) return false;
      if (q) {
        var hay = (appt.patientName + " " + appt.doctorName + " " + appt.specialty + " " + appt.reason).toLowerCase();
        if (hay.indexOf(q) === -1) return false;
      }
      return true;
    });
  }

  function calculateAgeFromDob(dobStr) {
    if (!dobStr || typeof dobStr !== "string") return null;
    var parsed = parseDateKey(dobStr);
    if (!parsed) return null;
    var today = new Date();
    if (parsed.getTime() > today.getTime()) return null;
    var age = today.getFullYear() - parsed.getFullYear();
    var monthDiff = today.getMonth() - parsed.getMonth();
    if (monthDiff < 0 || (monthDiff === 0 && today.getDate() < parsed.getDate())) {
      age--;
    }
    return age >= 0 ? age : null;
  }

  function getAppointmentPatientDemographics(appt) {
    var dob = appt && appt.patientDob ? appt.patientDob : "";
    var gender = appt && appt.patientGender ? appt.patientGender : "";
    if ((!dob || !gender) && appt && appt.patientUsername && db && Array.isArray(db.users)) {
      for (var i = 0; i < db.users.length; i++) {
        if (db.users[i].username === appt.patientUsername) {
          if (!dob && db.users[i].dob) dob = db.users[i].dob;
          if (!gender && db.users[i].gender) gender = db.users[i].gender;
          break;
        }
      }
    }
    var age = calculateAgeFromDob(dob);
    var ageLabel = age !== null ? (age === 0 ? "<1 yr" : age + (age === 1 ? " yr" : " yrs")) : "";
    return {
      dob: dob,
      age: age,
      ageLabel: ageLabel,
      gender: gender
    };
  }

  function buildAppointmentRowHtml(appt, isDoctorOrAdmin) {
    var statusClass = appt.status === "Completed" ? "status-success" : "status-warning";
    var demographics = getAppointmentPatientDemographics(appt);
    var demoParts = [];
    if (demographics.ageLabel) demoParts.push("Age: " + demographics.ageLabel);
    if (demographics.gender) demoParts.push("Gender: " + demographics.gender);
    var demoInlineHtml =
      isDoctorOrAdmin && demoParts.length > 0
        ? '<span class="appt-demo-text tabular-nums">(' + escapeHtml(demoParts.join(" · ")) + ")</span>"
        : "";

    var rxHtml = "";
    if (appt.prescription) {
      rxHtml =
        '<div class="appointment-rx-preview">' +
        "<strong>Diagnosis:</strong> " +
        escapeHtml(appt.prescription.diagnosis) +
        "<br><strong>Rx:</strong> " +
        escapeHtml(appt.prescription.medications).replace(/\n/g, " · ") +
        "</div>";
    }

    var btns = "";
    if (isDoctorOrAdmin) {
      btns +=
        '<button type="button" class="btn btn-primary btn-sm" data-write-rx="' +
        escapeHtml(appt.id) +
        '">' +
        (appt.prescription ? "Edit E-Prescription" : "Add Diagnosis / E-Rx") +
        "</button>";
      if (appt.status !== "Completed") {
        btns +=
          '<button type="button" class="btn btn-outline btn-sm" data-complete-appt="' +
          escapeHtml(appt.id) +
          '">Mark Completed</button>';
      } else {
        btns +=
          '<button type="button" class="btn btn-outline btn-sm" data-notify-patient="' +
          escapeHtml(appt.id) +
          '">Notify Patient</button>';
      }
    }
    if (appt.prescription) {
      btns +=
        '<button type="button" class="btn btn-outline btn-sm" data-print-rx="' +
        escapeHtml(appt.id) +
        '">Print E-Prescription</button>';
    }
    btns +=
      '<button type="button" class="btn btn-outline btn-sm" data-print-appt-invoice="' +
      escapeHtml(appt.id) +
      '">Receipt</button>' +
      '<button type="button" class="btn btn-secondary btn-sm" data-wa-reminder="' +
      escapeHtml(appt.id) +
      '">WhatsApp Reminder</button>';

    return (
      '<div class="appointment-row">' +
      '<div class="appointment-info">' +
      '<div class="appointment-title">' +
      escapeHtml(appt.patientName) +
      " " +
      demoInlineHtml +
      " — " +
      escapeHtml(appt.doctorName) +
      ' <span class="status-label ' +
      statusClass +
      '">' +
      escapeHtml(appt.status) +
      "</span></div>" +
      '<div class="appointment-meta tabular-nums">' +
      escapeHtml(appt.specialty) +
      " · " +
      escapeHtml(appt.date) +
      " at " +
      escapeHtml(appt.time) +
      " · Phone: " +
      escapeHtml(appt.patientPhone || "N/A") +
      " · Fee Paid: " +
      escapeHtml(formatRs(appt.finalFee)) +
      (appt.discountPercent > 0 ? " (10% Member Discount)" : " (Standard Guest Rate)") +
      (appt.patientNotifiedAt ? " · Notified " + escapeHtml(formatTimeOnly(appt.patientNotifiedAt)) : "") +
      "</div>" +
      '<div class="appointment-meta">Reason: ' +
      escapeHtml(appt.reason) +
      "</div>" +
      rxHtml +
      "</div>" +
      '<div class="appointment-actions">' +
      btns +
      "</div>" +
      "</div>"
    );
  }

  function renderAppointmentsCalendar(scopedList) {
    var gridEl = document.getElementById("appointments-calendar-grid");
    var labelEl = document.getElementById("calendar-month-label");
    if (!gridEl || !labelEl) return;

    var monthStart = new Date(calendarState.year, calendarState.month, 1);
    labelEl.textContent = monthStart.toLocaleDateString("en-US", {
      month: "long",
      year: "numeric"
    });

    var byDate = {};
    for (var i = 0; i < scopedList.length; i++) {
      var a = scopedList[i];
      if (!byDate[a.date]) {
        byDate[a.date] = { scheduled: 0, completed: 0, total: 0 };
      }
      byDate[a.date].total++;
      if (a.status === "Completed") {
        byDate[a.date].completed++;
      } else {
        byDate[a.date].scheduled++;
      }
    }

    var startWeekday = monthStart.getDay();
    var daysInMonth = new Date(calendarState.year, calendarState.month + 1, 0).getDate();
    var totalCells = Math.ceil((startWeekday + daysInMonth) / 7) * 7;
    var gridStartDate = new Date(calendarState.year, calendarState.month, 1 - startWeekday);
    var todayKey = toLocalDateKey(new Date());

    var cellsHtml = [];
    for (var c = 0; c < totalCells; c++) {
      var cellDate = new Date(
        gridStartDate.getFullYear(),
        gridStartDate.getMonth(),
        gridStartDate.getDate() + c
      );
      var key = toLocalDateKey(cellDate);
      var isOutside = cellDate.getMonth() !== calendarState.month;
      var isToday = key === todayKey;
      var isSelected = key === calendarState.selectedDate;
      var stats = byDate[key];

      var classes = ["calendar-day-cell"];
      if (isOutside) classes.push("is-outside");
      if (isToday) classes.push("is-today");
      if (isSelected) classes.push("is-selected");

      var indicatorsHtml = "";
      if (stats && stats.total > 0) {
        if (stats.scheduled > 0) {
          indicatorsHtml +=
            '<span class="calendar-visit-chip calendar-visit-sched tabular-nums">' +
            stats.scheduled +
            " scheduled</span>";
        }
        if (stats.completed > 0) {
          indicatorsHtml +=
            '<span class="calendar-visit-chip calendar-visit-done tabular-nums">' +
            stats.completed +
            " completed</span>";
        }
      }

      cellsHtml.push(
        '<button type="button" class="' +
          classes.join(" ") +
          '" data-cal-date="' +
          escapeHtml(key) +
          '" role="gridcell" aria-selected="' +
          (isSelected ? "true" : "false") +
          '" aria-label="' +
          escapeHtml(formatHumanDate(key)) +
          (stats ? ", " + stats.total + " consultations" : ", no consultations") +
          '">' +
          '<div class="calendar-day-top">' +
          '<span class="calendar-day-num">' +
          cellDate.getDate() +
          "</span>" +
          (isToday ? '<span class="calendar-today-tag">Today</span>' : "") +
          "</div>" +
          '<div class="calendar-day-indicators">' +
          indicatorsHtml +
          "</div>" +
          "</button>"
      );
    }

    gridEl.innerHTML = cellsHtml.join("");
  }

  function renderSelectedDayPanel(scopedList, isDoctorOrAdmin, isPatientOrGuest) {
    var titleEl = document.getElementById("selected-day-title");
    var countEl = document.getElementById("selected-day-count");
    var listEl = document.getElementById("selected-day-appointments");
    var bookDateBtn = document.getElementById("btn-book-selected-date");
    if (!titleEl || !countEl || !listEl) return;

    var selectedKey = calendarState.selectedDate;
    titleEl.textContent = formatHumanDate(selectedKey);
    if (bookDateBtn) {
      bookDateBtn.classList.toggle("hidden", !isPatientOrGuest);
    }

    var dayItems = scopedList.filter(function (appt) {
      return appt.date === selectedKey;
    });

    countEl.textContent =
      dayItems.length + (dayItems.length === 1 ? " consultation" : " consultations");

    if (dayItems.length === 0) {
      listEl.innerHTML =
        '<div class="empty-state">No consultations booked for ' +
        escapeHtml(formatHumanDate(selectedKey)) +
        "." +
        (isPatientOrGuest ? " Use 'Book This Date' above to schedule a visit." : "") +
        "</div>";
      return;
    }

    listEl.innerHTML = dayItems
      .map(function (appt) {
        return buildAppointmentRowHtml(appt, isDoctorOrAdmin);
      })
      .join("");
  }

  function renderAppointmentsSection() {
    var isPatientOrGuest = currentUser && (currentUser.role === "patient" || currentUser.role === "guest");
    var isDoctorOrAdmin = currentUser && (currentUser.role === "doctor" || currentUser.role === "admin");
    var bookingPanel = document.getElementById("patient-booking-panel");
    bookingPanel.classList.toggle("hidden", !isPatientOrGuest);

    if (isPatientOrGuest) {
      populateBookingForm();
    }

    var titleEl = document.getElementById("appointments-list-title");
    titleEl.textContent = isDoctorOrAdmin
      ? "Full Consultation Queue & E-Prescriptions"
      : "My Booked Appointments & Digital Prescriptions";

    var list = getScopedAppointments();

    renderAppointmentsCalendar(list);
    renderSelectedDayPanel(list, isDoctorOrAdmin, isPatientOrGuest);

    var container = document.getElementById("appointments-list");
    if (list.length === 0) {
      container.innerHTML =
        '<div class="empty-state">No appointments found for this view. Book a consultation or adjust your filters.</div>';
      return;
    }

    container.innerHTML = list
      .map(function (appt) {
        return buildAppointmentRowHtml(appt, isDoctorOrAdmin);
      })
      .join("");
  }

  function populateBookingForm(preselectDoctorId) {
    var docSelect = document.getElementById("book-doctor");
    docSelect.innerHTML = db.doctors
      .map(function (doc) {
        return (
          '<option value="' +
          escapeHtml(doc.id) +
          '"' +
          (preselectDoctorId === doc.id ? " selected" : "") +
          ">" +
          escapeHtml(doc.name) +
          " (" +
          escapeHtml(doc.specialty) +
          " — " +
          escapeHtml(formatRs(doc.fee)) +
          ")</option>"
        );
      })
      .join("");

    if (preselectDoctorId) {
      docSelect.value = preselectDoctorId;
    }

    var dateInput = document.getElementById("book-date");
    if (!dateInput.value) {
      dateInput.value = new Date().toISOString().slice(0, 10);
    }

    var nameInput = document.getElementById("book-patient-name");
    var phoneInput = document.getElementById("book-patient-phone");
    var dobInput = document.getElementById("book-patient-dob");
    var genderSelect = document.getElementById("book-patient-gender");

    if (currentUser.role === "patient") {
      var userRecord = null;
      for (var u = 0; u < db.users.length; u++) {
        if (db.users[u].username === currentUser.username) {
          userRecord = db.users[u];
          break;
        }
      }
      var defaultDob = currentUser.dob || (userRecord && userRecord.dob) || "";
      var defaultGender = currentUser.gender || (userRecord && userRecord.gender) || "";
      if (!nameInput.value) nameInput.value = currentUser.fullName;
      if (!phoneInput.value) phoneInput.value = currentUser.phone || "+92-300-5551204";
      if (dobInput && !dobInput.value && defaultDob) dobInput.value = defaultDob;
      if (genderSelect && !genderSelect.value && defaultGender) genderSelect.value = defaultGender;
    }

    var noteEl = document.getElementById("booking-discount-note");
    if (currentUser.role === "patient") {
      noteEl.textContent = "Registered Member Account detected: 10% automatic discount applied to consultation fees.";
      noteEl.className = "text-muted-sm text-success";
    } else {
      noteEl.textContent = "Guest Patient mode: 0% discount applied. Register a Patient Account for 10% off.";
      noteEl.className = "text-muted-sm text-warning";
    }

    updateBookingFeePreview();
  }

  function updateBookingFeePreview() {
    var docId = document.getElementById("book-doctor").value;
    var doc = findById(db.doctors, docId) || db.doctors[0];
    var baseFee = doc ? doc.fee : 0;
    var rate = getDiscountRateForUser(currentUser);
    var discountAmt = Math.round(baseFee * rate);
    var total = baseFee - discountAmt;

    document.getElementById("book-fee-base").textContent = formatRs(baseFee);
    document.getElementById("book-fee-discount").textContent =
      formatRs(discountAmt) + " (" + Math.round(rate * 100) + "%)";
    document.getElementById("book-fee-total").textContent = formatRs(total);
  }

  function handleBookingSubmit(e) {
    e.preventDefault();
    var docId = document.getElementById("book-doctor").value;
    var doc = findById(db.doctors, docId);
    if (!doc) {
      showToast("Please select a valid specialist doctor.", "error");
      return;
    }

    var dateVal = document.getElementById("book-date").value;
    var timeVal = document.getElementById("book-time").value;
    var patientName = document.getElementById("book-patient-name").value.trim();
    var patientPhone = document.getElementById("book-patient-phone").value.trim();
    var patientDob = document.getElementById("book-patient-dob").value;
    var patientGender = document.getElementById("book-patient-gender").value;
    var reason = document.getElementById("book-reason").value.trim();

    if (!dateVal || !patientName || !patientPhone || !patientDob || !patientGender || !reason) {
      showToast("Please complete all booking fields including Date of Birth and Gender.", "error");
      return;
    }
    if (calculateAgeFromDob(patientDob) === null) {
      showToast("Please enter a valid Date of Birth that is not in the future.", "error");
      return;
    }

    var rate = getDiscountRateForUser(currentUser);
    var discountAmt = Math.round(doc.fee * rate);
    var finalFee = doc.fee - discountAmt;

    var appt = {
      id: "appt-" + Date.now(),
      doctorId: doc.id,
      doctorName: doc.name,
      specialty: doc.specialty,
      patientUsername: currentUser.username,
      patientName: patientName,
      patientPhone: patientPhone,
      patientDob: patientDob,
      patientGender: patientGender,
      date: dateVal,
      time: timeVal,
      reason: reason,
      baseFee: doc.fee,
      discountPercent: Math.round(rate * 100),
      discountAmount: discountAmt,
      finalFee: finalFee,
      status: "Scheduled",
      createdAt: new Date().toISOString(),
      prescription: null
    };

    db.appointments.unshift(appt);
    addTransaction(
      "SALE",
      "Consultation Fee — " +
        doc.name +
        " (" +
        patientName +
        (rate > 0 ? ", 10% Member Discount" : ", Guest Rate") +
        ")",
      finalFee,
      patientName
    );
    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "Appointment Booked",
      "Booked " + doc.name + " on " + dateVal + " " + timeVal + " (" + formatRs(finalFee) + ").",
      "INFO"
    );
    autoSaveDatabase();

    var bookedDt = parseDateKey(dateVal);
    if (bookedDt) {
      calendarState.year = bookedDt.getFullYear();
      calendarState.month = bookedDt.getMonth();
      calendarState.selectedDate = dateVal;
    }

    document.getElementById("book-reason").value = "";
    renderAppointmentsSection();
    openPrintableAppointmentInvoice(appt.id);
    showToast("Consultation confirmed and receipt generated.", "success");
  }

  function openPrescriptionModal(apptId) {
    var appt = findById(db.appointments, apptId);
    if (!appt) return;
    var demographics = getAppointmentPatientDemographics(appt);
    var demoParts = [];
    if (demographics.ageLabel) demoParts.push("Age: " + demographics.ageLabel);
    if (demographics.gender) demoParts.push(demographics.gender);
    document.getElementById("rx-appt-id").value = appt.id;
    document.getElementById("rx-patient-summary").innerHTML =
      "<strong>Patient:</strong> " +
      escapeHtml(appt.patientName) +
      (demoParts.length > 0 ? " (" + escapeHtml(demoParts.join(" · ")) + ")" : "") +
      " · <strong>Doctor:</strong> " +
      escapeHtml(appt.doctorName) +
      " (" +
      escapeHtml(appt.specialty) +
      ")<br><strong>Symptoms:</strong> " +
      escapeHtml(appt.reason);

    var rx = appt.prescription;
    document.getElementById("rx-diagnosis").value = rx ? rx.diagnosis : "";
    document.getElementById("rx-medications").value = rx ? rx.medications : "";
    document.getElementById("rx-notes").value = rx ? rx.notes : "";
    document.getElementById("rx-followup").value = rx ? rx.followUp : "";
    openModal("modal-prescription");
  }

  function handlePrescriptionSubmit(e) {
    e.preventDefault();
    var apptId = document.getElementById("rx-appt-id").value;
    var appt = findById(db.appointments, apptId);
    if (!appt) return;

    var diagnosis = document.getElementById("rx-diagnosis").value.trim();
    var medications = document.getElementById("rx-medications").value.trim();
    var notes = document.getElementById("rx-notes").value.trim();
    var followUp = document.getElementById("rx-followup").value;

    if (!diagnosis || !medications) {
      showToast("Diagnosis and Prescribed Medicines are required.", "error");
      return;
    }

    var wasCompleted = appt.status === "Completed";
    appt.prescription = {
      diagnosis: diagnosis,
      medications: medications,
      notes: notes || "Take medications as directed.",
      followUp: followUp || "",
      prescribedBy: currentUser.fullName,
      prescribedAt: new Date().toISOString()
    };
    appt.status = "Completed";

    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "E-Prescription Saved",
      "Issued digital diagnosis & prescription for " + appt.patientName + " (" + appt.id + ").",
      "INFO"
    );
    autoSaveDatabase();
    closeModal("modal-prescription");
    if (!wasCompleted) {
      notifyPatientAppointmentCompleted(appt.id, true);
    } else {
      renderAppointmentsSection();
      showToast("E-Prescription updated for " + appt.patientName + ".", "success");
    }
  }

  function notifyPatientAppointmentCompleted(apptId, requestPermissionIfNeeded) {
    var appt = findById(db.appointments, apptId);
    if (!appt) return;
    if (appt.status !== "Completed") {
      showToast("Complete the consultation before notifying the patient.", "warning");
      return;
    }

    var title = "Danial-Medical-Center — Consultation Completed";
    var body =
      appt.patientName +
      ", your consultation with " +
      appt.doctorName +
      " (" +
      appt.specialty +
      ") is now Completed." +
      (appt.prescription ? " Your E-Prescription is ready." : "");
    var tag = "appt-completed-" + appt.id;

    var sentDesktop = dispatchBrowserNotification(title, body, tag);
    if (
      !sentDesktop &&
      requestPermissionIfNeeded &&
      typeof window !== "undefined" &&
      "Notification" in window &&
      window.Notification.permission === "default"
    ) {
      try {
        var permPromise = window.Notification.requestPermission(function (perm) {
          if (perm === "granted") {
            dispatchBrowserNotification(title, body, tag);
          }
        });
        if (permPromise && typeof permPromise.then === "function") {
          permPromise.then(function (perm) {
            if (perm === "granted") {
              dispatchBrowserNotification(title, body, tag);
            }
          });
        }
      } catch (e) {
        /* fallback gracefully to visual toast */
      }
    }

    appt.patientNotifiedAt = new Date().toISOString();
    addAuditLog(
      currentUser ? currentUser.fullName : appt.doctorName,
      currentUser ? currentUser.role : "doctor",
      "Patient Notified (Completed)",
      "Sent completion notification to " + appt.patientName + " for " + appt.id + ".",
      "INFO"
    );
    autoSaveDatabase();
    renderAppointmentsSection();
    showToast(
      "Patient notified: " + appt.patientName + " — Consultation with " + appt.doctorName + " marked Completed.",
      "success"
    );
  }

  function markAppointmentCompleted(apptId) {
    var appt = findById(db.appointments, apptId);
    if (!appt || appt.status === "Completed") return;
    appt.status = "Completed";
    addAuditLog(
      currentUser ? currentUser.fullName : appt.doctorName,
      currentUser ? currentUser.role : "doctor",
      "Appointment Completed",
      "Marked consultation " + appt.id + " (" + appt.patientName + ") as Completed.",
      "INFO"
    );
    notifyPatientAppointmentCompleted(appt.id, true);
  }

  /* =========================================================
     10. ONLINE PHARMACY STOREFRONT & CHECKOUT (10% MEMBER DISCOUNT)
     ========================================================= */
  var CATEGORY_IMAGE_ASSETS = {
    "Pain & Fever": "src/assets/images/cat_pain_fever_1795796740926.jpg",
    "Antibiotics": "src/assets/images/cat_antibiotics_1795796740326.jpg",
    "Chronic Care": "src/assets/images/cat_chronic_care_1795796741583.jpg",
    "Vitamins & First Aid": "src/assets/images/cat_vitamins_first_aid_1795796741290.jpg",
    "Medical Devices": "src/assets/images/cat_medical_devices_1795796742385.jpg"
  };

  function buildInlineCategoryFallbackSvg(category) {
    var safeLabel = escapeHtml(category || "Pharmacy Item");
    var accentHex = getBrandColor();
    var svg =
      '<svg xmlns="http://www.w3.org/2000/svg" width="400" height="300" viewBox="0 0 400 300">' +
      '<defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1">' +
      '<stop offset="0%" stop-color="#f0fdfa"/><stop offset="100%" stop-color="#e2e8f0"/>' +
      "</linearGradient></defs>" +
      '<rect width="400" height="300" fill="url(#g)"/>' +
      '<circle cx="200" cy="122" r="38" fill="' +
      accentHex +
      '" opacity="0.12"/>' +
      '<path d="M200 98v48M176 122h48" stroke="' +
      accentHex +
      '" stroke-width="6" stroke-linecap="round"/>' +
      '<text x="200" y="196" text-anchor="middle" font-family="Segoe UI, Arial, sans-serif" font-size="16" font-weight="600" fill="#0f172a">' +
      safeLabel +
      "</text></svg>";
    return "data:image/svg+xml;charset=UTF-8," + encodeURIComponent(svg);
  }

  function generateCategoryPlaceholderImage(category) {
    if (category && CATEGORY_IMAGE_ASSETS[category]) {
      return CATEGORY_IMAGE_ASSETS[category];
    }
    return buildInlineCategoryFallbackSvg(category);
  }

  function renderStoreCategoryVisualNav(categoryCounts) {
    var navEl = document.getElementById("store-category-visual-nav");
    if (!navEl) return;

    var totalCount = db.medicines.length;
    var tiles = [
      '<button type="button" class="category-tile' +
        (filters.storeCategory === "ALL" ? " is-active" : "") +
        '" data-visual-category="ALL">' +
        '<div class="category-tile-media">' +
        '<div class="category-tile-all-icon" aria-hidden="true">' +
        '<svg width="28" height="28" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">' +
        '<rect x="3" y="3" width="7" height="7" rx="1.5"/><rect x="14" y="3" width="7" height="7" rx="1.5"/><rect x="3" y="14" width="7" height="7" rx="1.5"/><rect x="14" y="14" width="7" height="7" rx="1.5"/>' +
        "</svg></div></div>" +
        '<span class="category-tile-label">All Categories</span>' +
        '<span class="category-tile-count tabular-nums">' +
        totalCount +
        " items</span>" +
        "</button>"
    ];

    Object.keys(categoryCounts)
      .sort()
      .forEach(function (cat) {
        var imgSrc = generateCategoryPlaceholderImage(cat);
        var fallbackSrc = buildInlineCategoryFallbackSvg(cat);
        tiles.push(
          '<button type="button" class="category-tile' +
            (filters.storeCategory === cat ? " is-active" : "") +
            '" data-visual-category="' +
            escapeHtml(cat) +
            '">' +
            '<div class="category-tile-media">' +
            '<img src="' +
            escapeHtml(imgSrc) +
            '" alt="' +
            escapeHtml(cat) +
            ' category" referrerpolicy="no-referrer" onerror="this.onerror=null;this.src=\'' +
            fallbackSrc +
            '\';" />' +
            "</div>" +
            '<span class="category-tile-label">' +
            escapeHtml(cat) +
            "</span>" +
            '<span class="category-tile-count tabular-nums">' +
            categoryCounts[cat] +
            (categoryCounts[cat] === 1 ? " item" : " items") +
            "</span>" +
            "</button>"
        );
      });

    navEl.innerHTML = tiles.join("");
  }

  var MAX_PHARMACY_RECENT_SEARCHES = 5;
  var storeSearchDebounceId = null;

  function getPharmacySearchHistoryKey() {
    return currentUser && currentUser.username ? currentUser.username : "guest";
  }

  function getPharmacySearchHistory() {
    ensurePharmacySearchHistorySchema();
    var key = getPharmacySearchHistoryKey();
    var list = db.pharmacySearchHistory[key];
    if (!Array.isArray(list)) {
      db.pharmacySearchHistory[key] = [];
      return [];
    }
    return list.slice(0, MAX_PHARMACY_RECENT_SEARCHES);
  }

  function savePharmacySearchTerm(rawTerm) {
    var term = String(rawTerm || "").trim();
    if (term.length < 2) return;
    ensurePharmacySearchHistorySchema();
    var key = getPharmacySearchHistoryKey();
    var existing = Array.isArray(db.pharmacySearchHistory[key]) ? db.pharmacySearchHistory[key] : [];
    var filtered = existing.filter(function (item) {
      return String(item).toLowerCase() !== term.toLowerCase();
    });
    filtered.unshift(term);
    if (filtered.length > MAX_PHARMACY_RECENT_SEARCHES) {
      filtered = filtered.slice(0, MAX_PHARMACY_RECENT_SEARCHES);
    }
    var changed =
      existing.length !== filtered.length ||
      existing[0] !== filtered[0];
    db.pharmacySearchHistory[key] = filtered;
    if (changed) {
      autoSaveDatabase();
    }
    renderRecentPharmacySearches();
  }

  function clearPharmacySearchHistory() {
    ensurePharmacySearchHistorySchema();
    var key = getPharmacySearchHistoryKey();
    db.pharmacySearchHistory[key] = [];
    autoSaveDatabase();
    renderRecentPharmacySearches();
  }

  function renderRecentPharmacySearches() {
    var container = document.getElementById("store-recent-searches");
    if (!container) return;
    var history = getPharmacySearchHistory();
    if (history.length === 0) {
      container.innerHTML = "";
      container.classList.add("hidden");
      return;
    }

    var currentQuery = String(filters.storeSearch || "").trim().toLowerCase();
    var chipsHtml = history
      .map(function (term) {
        var isActive = currentQuery && currentQuery === term.toLowerCase();
        return (
          '<button type="button" class="recent-search-chip' +
          (isActive ? " is-active" : "") +
          '" data-recent-search="' +
          escapeHtml(term) +
          '" title="Search again for ' +
          escapeHtml(term) +
          '">' +
          escapeHtml(term) +
          "</button>"
        );
      })
      .join("");

    container.innerHTML =
      '<span class="recent-searches-label">Recent:</span>' +
      chipsHtml +
      '<button type="button" id="btn-clear-recent-searches" class="recent-searches-clear" title="Clear recent search history">Clear</button>';
    container.classList.remove("hidden");
  }

  function renderPharmacyStore() {
    var bannerEl = document.getElementById("store-discount-banner");
    var rate = getDiscountRateForUser(currentUser);
    if (rate > 0) {
      bannerEl.textContent =
        "Registered Member Discount Active: 10% automatic savings applied on every medicine and health product.";
      bannerEl.className = "text-success";
    } else {
      bannerEl.textContent =
        "Guest Patient Mode (0% Discount): Sign in or register a Patient Account to unlock automatic 10% savings.";
      bannerEl.className = "text-warning";
    }

    var catSelect = document.getElementById("store-category-filter");
    var categoryCounts = {};
    for (var i = 0; i < db.medicines.length; i++) {
      var catName = db.medicines[i].category;
      categoryCounts[catName] = (categoryCounts[catName] || 0) + 1;
    }
    var catOpts = ['<option value="ALL">All Categories</option>'];
    Object.keys(categoryCounts)
      .sort()
      .forEach(function (c) {
        catOpts.push(
          '<option value="' +
            escapeHtml(c) +
            '"' +
            (filters.storeCategory === c ? " selected" : "") +
            ">" +
            escapeHtml(c) +
            "</option>"
        );
      });
    catSelect.innerHTML = catOpts.join("");

    renderStoreCategoryVisualNav(categoryCounts);
    renderRecentPharmacySearches();

    var q = filters.storeSearch.toLowerCase();
    var filtered = db.medicines.filter(function (med) {
      if (filters.storeCategory !== "ALL" && med.category !== filters.storeCategory) return false;
      if (q && (med.name + " " + med.category + " " + med.supplier).toLowerCase().indexOf(q) === -1) {
        return false;
      }
      return true;
    });

    var grid = document.getElementById("store-products-grid");
    if (filtered.length === 0) {
      grid.innerHTML = '<div class="empty-state">No medicines match your search criteria.</div>';
    } else {
      grid.innerHTML = filtered
        .map(function (med) {
          var stockStatus =
            med.stock <= 0
              ? '<span class="status-label status-danger">Out of Stock</span>'
              : med.stock < 10
              ? '<span class="status-label status-warning">Low Stock (' + med.stock + " left)</span>"
              : '<span class="status-label status-success">In Stock (' + med.stock + " units)</span>";

          var memberPrice = Math.round(med.retailPrice * (1 - rate));
          var priceHtml =
            rate > 0
              ? '<span class="fee-strike tabular-nums">' +
                escapeHtml(formatRs(med.retailPrice)) +
                '</span><strong class="fee-amount tabular-nums text-success">' +
                escapeHtml(formatRs(memberPrice)) +
                "</strong>"
              : '<strong class="fee-amount tabular-nums">' + escapeHtml(formatRs(med.retailPrice)) + "</strong>";

          var categoryImgSrc = generateCategoryPlaceholderImage(med.category);
          var fallbackImgSrc = buildInlineCategoryFallbackSvg(med.category);

          return (
            '<article class="product-card">' +
            '<div class="product-media-frame">' +
            '<img src="' +
            escapeHtml(categoryImgSrc) +
            '" alt="' +
            escapeHtml(med.category) +
            " — " +
            escapeHtml(med.name) +
            '" referrerpolicy="no-referrer" onerror="this.onerror=null;this.src=\'' +
            fallbackImgSrc +
            '\';" />' +
            "</div>" +
            "<div>" +
            '<div class="product-meta">' +
            escapeHtml(med.category) +
            " · " +
            escapeHtml(med.supplier) +
            "</div>" +
            '<h3 class="product-title">' +
            escapeHtml(med.name) +
            "</h3>" +
            "</div>" +
            '<div class="product-pricing">' +
            "<div>" +
            priceHtml +
            "</div>" +
            stockStatus +
            "</div>" +
            '<div class="product-controls">' +
            '<input type="number" class="qty-input tabular-nums" min="1" max="' +
            Math.max(1, med.stock) +
            '" value="1" id="qty-input-' +
            escapeHtml(med.id) +
            '" aria-label="Quantity for ' +
            escapeHtml(med.name) +
            '" ' +
            (med.stock <= 0 ? "disabled" : "") +
            " />" +
            '<button type="button" class="btn btn-primary btn-sm" data-add-to-cart="' +
            escapeHtml(med.id) +
            '" ' +
            (med.stock <= 0 ? "disabled" : "") +
            ">" +
            (med.stock <= 0 ? "Unavailable" : "Add to Cart") +
            "</button>" +
            "</div>" +
            "</article>"
          );
        })
        .join("");
    }

    renderCart();
  }

  function addToCart(medId) {
    var med = findById(db.medicines, medId);
    if (!med || med.stock <= 0) return;

    var qtyInput = document.getElementById("qty-input-" + medId);
    var requestedQty = qtyInput ? Math.max(1, parseInt(qtyInput.value, 10) || 1) : 1;

    var existing = null;
    for (var i = 0; i < cart.length; i++) {
      if (cart[i].medId === medId) {
        existing = cart[i];
        break;
      }
    }

    var currentCartQty = existing ? existing.qty : 0;
    if (currentCartQty + requestedQty > med.stock) {
      showToast("Only " + med.stock + " units of " + med.name + " available in stock.", "warning");
      return;
    }

    if (existing) {
      existing.qty += requestedQty;
    } else {
      cart.push({ medId: med.id, name: med.name, unitPrice: med.retailPrice, qty: requestedQty });
    }
    if (filters.storeSearch && filters.storeSearch.trim().length >= 2) {
      savePharmacySearchTerm(filters.storeSearch);
    }
    renderCart();
    showToast("Added " + requestedQty + " x " + med.name + " to cart.", "success");
  }

  function updateCartItemQty(medId, delta) {
    for (var i = 0; i < cart.length; i++) {
      if (cart[i].medId === medId) {
        var med = findById(db.medicines, medId);
        var nextQty = cart[i].qty + delta;
        if (nextQty <= 0) {
          cart.splice(i, 1);
        } else if (med && nextQty > med.stock) {
          showToast("Cannot exceed available stock (" + med.stock + " units).", "warning");
          return;
        } else {
          cart[i].qty = nextQty;
        }
        break;
      }
    }
    renderCart();
  }

  function renderCart() {
    var listEl = document.getElementById("cart-items");
    var subtotal = 0;
    for (var i = 0; i < cart.length; i++) {
      subtotal += cart[i].unitPrice * cart[i].qty;
    }

    var rate = getDiscountRateForUser(currentUser);
    var discount = Math.round(subtotal * rate);
    var total = subtotal - discount;

    if (cart.length === 0) {
      listEl.innerHTML = '<div class="empty-state">Your dispensing cart is empty.</div>';
    } else {
      listEl.innerHTML = cart
        .map(function (item) {
          return (
            '<div class="cart-item-row">' +
            "<div><strong>" +
            escapeHtml(item.name) +
            '</strong><br><span class="text-muted-sm tabular-nums">' +
            escapeHtml(formatRs(item.unitPrice)) +
            " each</span></div>" +
            '<div class="cart-item-qty">' +
            '<button type="button" class="btn-qty" data-cart-dec="' +
            escapeHtml(item.medId) +
            '" aria-label="Decrease quantity">-</button>' +
            '<span class="tabular-nums">' +
            item.qty +
            "</span>" +
            '<button type="button" class="btn-qty" data-cart-inc="' +
            escapeHtml(item.medId) +
            '" aria-label="Increase quantity">+</button>' +
            "</div>" +
            "</div>"
          );
        })
        .join("");
    }

    document.getElementById("cart-subtotal").textContent = formatRs(subtotal);
    document.getElementById("cart-discount-label").textContent =
      rate > 0 ? "Member Discount (10%)" : "Guest Discount (0%)";
    document.getElementById("cart-discount").textContent = "- " + formatRs(discount);
    document.getElementById("cart-total").textContent = formatRs(total);
    document.getElementById("btn-checkout-cart").disabled = cart.length === 0;
  }

  function handlePharmacyCheckout() {
    if (cart.length === 0) return;

    var lineItems = [];
    var subtotal = 0;

    for (var i = 0; i < cart.length; i++) {
      var cItem = cart[i];
      var med = findById(db.medicines, cItem.medId);
      if (!med || med.stock < cItem.qty) {
        showToast("Insufficient stock for " + cItem.name + ".", "error");
        return;
      }
      med.stock -= cItem.qty;
      var lineTotal = med.retailPrice * cItem.qty;
      subtotal += lineTotal;
      lineItems.push({
        name: med.name,
        qty: cItem.qty,
        unitPrice: med.retailPrice,
        lineTotal: lineTotal
      });
    }

    var rate = getDiscountRateForUser(currentUser);
    var discountAmount = Math.round(subtotal * rate);
    var totalPaid = subtotal - discountAmount;

    var summaryDesc = lineItems
      .map(function (li) {
        return li.name + " x" + li.qty;
      })
      .join(", ");

    addTransaction(
      "SALE",
      "Pharmacy Sale (" + summaryDesc + (rate > 0 ? " — 10% Member Discount" : " — Guest Rate") + ")",
      totalPaid,
      currentUser.fullName
    );
    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "Pharmacy Checkout",
      "Purchased " + summaryDesc + " for " + formatRs(totalPaid) + ".",
      "INFO"
    );

    var invoiceData = {
      invoiceNo: "INV-" + String(Date.now()).slice(-6),
      date: new Date().toISOString(),
      customerName: currentUser.fullName,
      customerRole: currentUser.role === "patient" ? "Registered Member (10% Discount)" : "Guest Patient (0% Discount)",
      items: lineItems,
      subtotal: subtotal,
      discountPercent: Math.round(rate * 100),
      discountAmount: discountAmount,
      total: totalPaid
    };

    cart = [];
    autoSaveDatabase();
    renderPharmacyStore();
    openPrintablePharmacyInvoice(invoiceData);
    showToast("Purchase complete! Digital receipt generated.", "success");
  }

  /* =========================================================
     11. PHARMACIST SUPPLIER & INVENTORY PORTAL
     ========================================================= */
  function renderInventoryPortal() {
    var lowCount = 0;
    var totalUnits = 0;
    var totalValue = 0;

    for (var i = 0; i < db.medicines.length; i++) {
      var m = db.medicines[i];
      totalUnits += m.stock;
      totalValue += m.stock * m.retailPrice;
      if (m.stock < 10) {
        lowCount++;
      }
    }

    document.getElementById("inv-kpi-skus").textContent = String(db.medicines.length);
    document.getElementById("inv-kpi-units").textContent = String(totalUnits);
    document.getElementById("inv-kpi-low").textContent = String(lowCount);
    document.getElementById("inv-kpi-value").textContent = formatRs(totalValue);

    var q = filters.invSearch.toLowerCase();
    var filtered = db.medicines.filter(function (med) {
      if (filters.invFilter === "LOW" && med.stock >= 10) return false;
      if (filters.invFilter === "OUT" && med.stock > 0) return false;
      if (q && (med.name + " " + med.category + " " + med.supplier).toLowerCase().indexOf(q) === -1) {
        return false;
      }
      return true;
    });

    var tbody = document.getElementById("inventory-tbody");
    if (filtered.length === 0) {
      tbody.innerHTML =
        '<tr><td colspan="7"><div class="empty-state">No medicines match the selected inventory filter.</div></td></tr>';
      return;
    }

    tbody.innerHTML = filtered
      .map(function (med) {
        var statusBadge =
          med.stock <= 0
            ? '<span class="status-label status-danger">Out of Stock</span>'
            : med.stock < 10
            ? '<span class="status-label status-warning">Low Stock (&lt; 10)</span>'
            : '<span class="status-label status-success">Healthy Stock</span>';

        return (
          "<tr>" +
          "<td><strong>" +
          escapeHtml(med.name) +
          '</strong><br><span class="text-muted-sm">' +
          escapeHtml(med.category) +
          "</span></td>" +
          "<td>" +
          escapeHtml(med.supplier) +
          "</td>" +
          '<td class="text-right mono tabular-nums">' +
          escapeHtml(formatRs(med.wholesaleCost)) +
          "</td>" +
          '<td class="text-right mono tabular-nums">' +
          escapeHtml(formatRs(med.retailPrice)) +
          "</td>" +
          '<td class="text-right mono tabular-nums"><strong>' +
          med.stock +
          "</strong></td>" +
          "<td>" +
          statusBadge +
          "</td>" +
          '<td class="text-right"><div class="table-actions">' +
          '<button type="button" class="btn btn-primary btn-sm" data-restock-med="' +
          escapeHtml(med.id) +
          '">+ Restock</button>' +
          '<button type="button" class="btn btn-outline btn-sm" data-edit-med="' +
          escapeHtml(med.id) +
          '">Edit</button>' +
          '<button type="button" class="btn btn-danger-outline btn-sm" data-delete-med="' +
          escapeHtml(med.id) +
          '">Delete</button>' +
          "</div></td>" +
          "</tr>"
        );
      })
      .join("");
  }

  function openMedicineModal(medId) {
    var form = document.getElementById("medicine-form");
    form.reset();
    document.getElementById("med-id").value = "";
    var stockGroup = document.getElementById("med-initial-stock-group");

    if (medId) {
      var med = findById(db.medicines, medId);
      if (!med) return;
      document.getElementById("modal-medicine-title").textContent = "Edit Medicine / Product";
      document.getElementById("med-id").value = med.id;
      document.getElementById("med-name").value = med.name;
      document.getElementById("med-category").value = med.category;
      document.getElementById("med-supplier").value = med.supplier;
      document.getElementById("med-wholesale").value = med.wholesaleCost;
      document.getElementById("med-retail").value = med.retailPrice;
      document.getElementById("med-stock").value = med.stock;
      stockGroup.classList.add("hidden");
      document.getElementById("med-expense-preview").textContent =
        "Use '+ Restock' in the inventory table to add units and record purchase expenses.";
    } else {
      document.getElementById("modal-medicine-title").textContent = "Add New Medicine / Product";
      stockGroup.classList.remove("hidden");
      updateNewMedExpensePreview();
    }
    openModal("modal-medicine");
  }

  function updateNewMedExpensePreview() {
    if (document.getElementById("med-id").value) return;
    var wholesale = Math.max(0, parseInt(document.getElementById("med-wholesale").value, 10) || 0);
    var stock = Math.max(0, parseInt(document.getElementById("med-stock").value, 10) || 0);
    var total = wholesale * stock;
    document.getElementById("med-expense-preview").textContent =
      stock > 0
        ? "Adding " +
          stock +
          " initial units will automatically log a PURCHASE expense of " +
          formatRs(total) +
          " in the financial ledger."
        : "Initial stock is 0 — no purchase expense will be logged yet.";
  }

  function handleMedicineFormSubmit(e) {
    e.preventDefault();
    var id = document.getElementById("med-id").value;
    var name = document.getElementById("med-name").value.trim();
    var category = document.getElementById("med-category").value;
    var supplier = document.getElementById("med-supplier").value.trim();
    var wholesale = Math.max(1, parseInt(document.getElementById("med-wholesale").value, 10) || 0);
    var retail = Math.max(1, parseInt(document.getElementById("med-retail").value, 10) || 0);
    var stock = Math.max(0, parseInt(document.getElementById("med-stock").value, 10) || 0);

    if (!name || !supplier) {
      showToast("Medicine Name and Supplier are required.", "error");
      return;
    }

    if (id) {
      var med = findById(db.medicines, id);
      if (med) {
        med.name = name;
        med.category = category;
        med.supplier = supplier;
        med.wholesaleCost = wholesale;
        med.retailPrice = retail;
        addAuditLog(currentUser.fullName, currentUser.role, "Product Updated", "Updated pricing/details for " + name + ".", "INFO");
        showToast("Product details updated.", "success");
      }
    } else {
      db.medicines.unshift({
        id: "med-" + Date.now(),
        name: name,
        category: category,
        supplier: supplier,
        wholesaleCost: wholesale,
        retailPrice: retail,
        stock: stock
      });
      if (stock > 0) {
        var totalCost = wholesale * stock;
        addTransaction(
          "PURCHASE",
          "New Stock Added: " + name + " (" + stock + " units @ " + formatRs(wholesale) + ")",
          totalCost,
          currentUser.fullName
        );
      }
      addAuditLog(
        currentUser.fullName,
        currentUser.role,
        "Product Listed",
        "Added " + name + " (" + stock + " initial units, Supplier: " + supplier + ").",
        "INFO"
      );
      showToast("Product added and stock expense recorded.", "success");
    }

    autoSaveDatabase();
    closeModal("modal-medicine");
    renderInventoryPortal();
  }

  function openRestockModal(medId) {
    var med = findById(db.medicines, medId);
    if (!med) return;
    document.getElementById("restock-med-id").value = med.id;
    document.getElementById("restock-med-name").textContent = med.name;
    document.getElementById("restock-current-qty").textContent = String(med.stock);
    document.getElementById("restock-qty").value = "20";
    document.getElementById("restock-cost").value = String(med.wholesaleCost);
    updateRestockTotalPreview();
    openModal("modal-restock");
  }

  function updateRestockTotalPreview() {
    var qty = Math.max(0, parseInt(document.getElementById("restock-qty").value, 10) || 0);
    var cost = Math.max(0, parseInt(document.getElementById("restock-cost").value, 10) || 0);
    document.getElementById("restock-total-cost").textContent = formatRs(qty * cost);
  }

  function handleRestockSubmit(e) {
    e.preventDefault();
    var medId = document.getElementById("restock-med-id").value;
    var med = findById(db.medicines, medId);
    if (!med) return;

    var qty = Math.max(1, parseInt(document.getElementById("restock-qty").value, 10) || 0);
    var cost = Math.max(1, parseInt(document.getElementById("restock-cost").value, 10) || 0);
    var totalExpense = qty * cost;

    med.stock += qty;
    med.wholesaleCost = cost;

    addTransaction(
      "PURCHASE",
      "Stock Restock: " + med.name + " (+" + qty + " units @ " + formatRs(cost) + ")",
      totalExpense,
      currentUser.fullName
    );
    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "Inventory Restocked",
      "Added " + qty + " units of " + med.name + " (Expense: " + formatRs(totalExpense) + ").",
      "INFO"
    );
    autoSaveDatabase();
    closeModal("modal-restock");
    renderInventoryPortal();
    showToast("Restocked " + qty + " units & logged PURCHASE expense (" + formatRs(totalExpense) + ").", "success");
  }

  function deleteMedicine(medId) {
    var idx = -1;
    for (var i = 0; i < db.medicines.length; i++) {
      if (db.medicines[i].id === medId) {
        idx = i;
        break;
      }
    }
    if (idx === -1) return;
    var removed = db.medicines.splice(idx, 1)[0];
    addAuditLog(currentUser.fullName, currentUser.role, "Product Deleted", "Removed " + removed.name + " from inventory.", "WARNING");
    autoSaveDatabase();
    renderInventoryPortal();
    showToast("Deleted " + removed.name + ".", "warning");
  }

  /* =========================================================
     12. PRINTABLE INVOICES, E-PRESCRIPTIONS & WHATSAPP REMINDER
     ========================================================= */
  function openPrintablePharmacyInvoice(inv) {
    var titleEl = document.getElementById("modal-print-title");
    if (titleEl) titleEl.textContent = "Pharmacy Digital Invoice";
    var rows = inv.items
      .map(function (it) {
        return (
          "<tr>" +
          "<td>" +
          escapeHtml(it.name) +
          "</td>" +
          '<td class="text-right tabular-nums">' +
          it.qty +
          "</td>" +
          '<td class="text-right tabular-nums">' +
          escapeHtml(formatRs(it.unitPrice)) +
          "</td>" +
          '<td class="text-right tabular-nums">' +
          escapeHtml(formatRs(it.lineTotal)) +
          "</td>" +
          "</tr>"
        );
      })
      .join("");

    document.getElementById("printable-document").innerHTML =
      '<div class="invoice-top">' +
      '<div><div class="invoice-clinic-name">Danial-Medical-Center Clinic &amp; Pharmacy</div>' +
      '<div class="text-muted-sm">Sector F-10 Markaz, Islamabad · Community ICT Portal</div></div>' +
      '<div class="invoice-meta"><strong>PHARMACY INVOICE</strong><br>Receipt #: <span class="mono">' +
      escapeHtml(inv.invoiceNo) +
      "</span><br>Date: " +
      escapeHtml(formatDateTime(inv.date)) +
      "</div></div>" +
      '<div class="invoice-party-grid">' +
      "<div><strong>Billed To:</strong><br>" +
      escapeHtml(inv.customerName) +
      "<br>" +
      escapeHtml(inv.customerRole) +
      "</div>" +
      "<div><strong>Dispensing Unit:</strong><br>Danial-Medical-Center Central Pharmacy<br>Verified Local Offline Transaction</div>" +
      "</div>" +
      '<table class="data-table"><thead><tr><th>Item Description</th><th class="text-right">Qty</th><th class="text-right">Unit Price</th><th class="text-right">Amount</th></tr></thead><tbody>' +
      rows +
      "</tbody></table>" +
      '<div class="invoice-totals-box">' +
      '<div class="cart-row"><span>Subtotal:</span><span class="tabular-nums">' +
      escapeHtml(formatRs(inv.subtotal)) +
      "</span></div>" +
      '<div class="cart-row"><span>Discount (' +
      inv.discountPercent +
      '%):</span><span class="tabular-nums text-success">- ' +
      escapeHtml(formatRs(inv.discountAmount)) +
      "</span></div>" +
      '<div class="cart-row cart-row-total"><strong>Total Paid:</strong><strong class="tabular-nums">' +
      escapeHtml(formatRs(inv.total)) +
      "</strong></div>" +
      "</div>" +
      '<div class="invoice-footer-note">Thank you for choosing Danial-Medical-Center. Wishing you a speedy recovery.</div>';

    openModal("modal-print");
  }

  function openPrintableAppointmentInvoice(apptId) {
    var appt = findById(db.appointments, apptId);
    if (!appt) return;
    var titleEl = document.getElementById("modal-print-title");
    if (titleEl) titleEl.textContent = "Appointment Consultation Receipt";
    document.getElementById("printable-document").innerHTML =
      '<div class="invoice-top">' +
      '<div><div class="invoice-clinic-name">Danial-Medical-Center Clinic &amp; Pharmacy</div>' +
      '<div class="text-muted-sm">Sector F-10 Markaz, Islamabad · Consultation Receipt</div></div>' +
      '<div class="invoice-meta"><strong>APPOINTMENT RECEIPT</strong><br>Ref #: <span class="mono">' +
      escapeHtml(appt.id.toUpperCase()) +
      "</span><br>Issued: " +
      escapeHtml(formatDateTime(appt.createdAt)) +
      "</div></div>" +
      '<div class="invoice-party-grid">' +
      "<div><strong>Patient Details:</strong><br>" +
      escapeHtml(appt.patientName) +
      "<br>Phone: " +
      escapeHtml(appt.patientPhone) +
      "</div>" +
      "<div><strong>Specialist &amp; Slot:</strong><br>" +
      escapeHtml(appt.doctorName) +
      " (" +
      escapeHtml(appt.specialty) +
      ")<br>" +
      escapeHtml(appt.date) +
      " at " +
      escapeHtml(appt.time) +
      "</div>" +
      "</div>" +
      '<table class="data-table"><thead><tr><th>Service</th><th class="text-right">Base Fee</th><th class="text-right">Discount</th><th class="text-right">Payable</th></tr></thead><tbody>' +
      "<tr><td>Specialist Consultation — " +
      escapeHtml(appt.doctorName) +
      '</td><td class="text-right tabular-nums">' +
      escapeHtml(formatRs(appt.baseFee)) +
      '</td><td class="text-right tabular-nums text-success">' +
      escapeHtml(formatRs(appt.discountAmount)) +
      " (" +
      appt.discountPercent +
      "%)</td>" +
      '<td class="text-right tabular-nums"><strong>' +
      escapeHtml(formatRs(appt.finalFee)) +
      "</strong></td></tr>" +
      "</tbody></table>" +
      '<div class="invoice-footer-note">Please arrive 10 minutes before your scheduled consultation slot.</div>';

    openModal("modal-print");
  }

  function openPrintablePrescription(apptId) {
    var appt = findById(db.appointments, apptId);
    if (!appt || !appt.prescription) return;
    var rx = appt.prescription;
    var titleEl = document.getElementById("modal-print-title");
    if (titleEl) titleEl.textContent = "Digital E-Prescription";

    document.getElementById("printable-document").innerHTML =
      '<div class="invoice-top">' +
      '<div><div class="invoice-clinic-name">Danial-Medical-Center — Digital E-Prescription</div>' +
      '<div class="text-muted-sm">Sector F-10 Markaz, Islamabad · Clinical Care Record</div></div>' +
      '<div class="invoice-meta"><strong>E-PRESCRIPTION</strong><br>Visit ID: <span class="mono">' +
      escapeHtml(appt.id.toUpperCase()) +
      "</span><br>Date: " +
      escapeHtml(formatDateTime(rx.prescribedAt)) +
      "</div></div>" +
      '<div class="invoice-party-grid">' +
      "<div><strong>Patient:</strong> " +
      escapeHtml(appt.patientName) +
      "<br><strong>Contact:</strong> " +
      escapeHtml(appt.patientPhone) +
      "</div>" +
      "<div><strong>Prescribing Physician:</strong> " +
      escapeHtml(rx.prescribedBy || appt.doctorName) +
      "<br><strong>Department:</strong> " +
      escapeHtml(appt.specialty) +
      "</div>" +
      "</div>" +
      '<div class="appointment-rx-preview">' +
      "<strong>Clinical Diagnosis:</strong> " +
      escapeHtml(rx.diagnosis) +
      "<br><br><strong>Rx (Prescribed Medications &amp; Regimen):</strong><br>" +
      escapeHtml(rx.medications).replace(/\n/g, "<br>") +
      "<br><br><strong>Physician Advice:</strong> " +
      escapeHtml(rx.notes) +
      (rx.followUp ? "<br><strong>Follow-Up Date:</strong> " + escapeHtml(rx.followUp) : "") +
      "</div>" +
      '<div class="invoice-footer-note">Digitally signed in Danial-Medical-Center Clinic ICT Portal. Present at pharmacy for dispensing.</div>';

    openModal("modal-print");
  }

  var activeWaAppt = null;
  function openWhatsAppReminderModal(apptId) {
    var appt = findById(db.appointments, apptId);
    if (!appt) return;
    activeWaAppt = appt;
    var msg =
      "Assalam-o-Alaikum " +
      appt.patientName +
      ",\n\n" +
      "This is a reminder from Danial-Medical-Center Clinic for your upcoming consultation:\n" +
      "• Specialist: " +
      appt.doctorName +
      " (" +
      appt.specialty +
      ")\n" +
      "• Date & Time: " +
      appt.date +
      " at " +
      appt.time +
      "\n" +
      "• Ref ID: " +
      appt.id.toUpperCase() +
      "\n\n" +
      "Please bring any previous lab reports. Reply CONFIRM if attending.";

    document.getElementById("wa-recipient-phone").textContent = appt.patientPhone || "Not provided";
    document.getElementById("wa-message-body").textContent = msg;
    openModal("modal-whatsapp");
  }

  /* =========================================================
     12B. CLINIC BRANDING & GLOBAL THEME SETTINGS
     ========================================================= */
  var pendingBrandColor = DEFAULT_BRAND_COLOR;

  function normalizeHexColor(val) {
    if (typeof val !== "string") return null;
    var trimmed = val.trim();
    if (/^#[0-9a-fA-F]{6}$/.test(trimmed)) {
      return trimmed.toLowerCase();
    }
    return null;
  }

  function hexToRgb(hex) {
    var clean = hex.replace("#", "");
    return {
      r: parseInt(clean.slice(0, 2), 16),
      g: parseInt(clean.slice(2, 4), 16),
      b: parseInt(clean.slice(4, 6), 16)
    };
  }

  function rgbToHex(r, g, b) {
    function toHex(n) {
      var clamped = Math.max(0, Math.min(255, Math.round(n)));
      return (clamped < 16 ? "0" : "") + clamped.toString(16);
    }
    return "#" + toHex(r) + toHex(g) + toHex(b);
  }

  function mixHexColors(hexA, hexB, weightB) {
    var a = hexToRgb(hexA);
    var b = hexToRgb(hexB);
    return rgbToHex(
      a.r * (1 - weightB) + b.r * weightB,
      a.g * (1 - weightB) + b.g * weightB,
      a.b * (1 - weightB) + b.b * weightB
    );
  }

  function getContrastColorForHex(hex) {
    var c = hexToRgb(hex);
    var luminance = (0.299 * c.r + 0.587 * c.g + 0.114 * c.b) / 255;
    return luminance > 0.62 ? "#0f172a" : "#ffffff";
  }

  function getBrandColor() {
    if (db && db.settings && normalizeHexColor(db.settings.brandColor)) {
      return normalizeHexColor(db.settings.brandColor);
    }
    return DEFAULT_BRAND_COLOR;
  }

  function applyBrandTheme(hexColor) {
    var valid = normalizeHexColor(hexColor) || DEFAULT_BRAND_COLOR;
    var rgb = hexToRgb(valid);
    var hover = mixHexColors(valid, "#000000", 0.18);
    var tint = mixHexColors(valid, "#ffffff", 0.92);
    var border = mixHexColors(valid, "#ffffff", 0.68);
    var contrast = getContrastColorForHex(valid);
    var ring = "rgba(" + rgb.r + ", " + rgb.g + ", " + rgb.b + ", 0.16)";

    var rootStyle = document.documentElement.style;
    rootStyle.setProperty("--accent", valid);
    rootStyle.setProperty("--accent-hover", hover);
    rootStyle.setProperty("--accent-tint", tint);
    rootStyle.setProperty("--accent-border", border);
    rootStyle.setProperty("--accent-contrast", contrast);
    rootStyle.setProperty("--accent-ring", ring);

    var activeHexEl = document.getElementById("branding-active-hex");
    if (activeHexEl) {
      activeHexEl.textContent = valid.toUpperCase();
    }
  }

  function renderClinicBrandingPanel() {
    pendingBrandColor = getBrandColor();
    syncBrandingInputs(pendingBrandColor);
  }

  function syncBrandingInputs(hex) {
    var valid = normalizeHexColor(hex) || DEFAULT_BRAND_COLOR;
    pendingBrandColor = valid;

    var pickerEl = document.getElementById("brand-color-picker");
    var hexEl = document.getElementById("brand-color-hex");
    if (pickerEl) pickerEl.value = valid;
    if (hexEl) hexEl.value = valid;

    var presetGrid = document.getElementById("branding-preset-grid");
    if (presetGrid) {
      presetGrid.innerHTML = BRAND_PRESETS.map(function (preset) {
        var isActive = preset.hex.toLowerCase() === valid;
        return (
          '<button type="button" class="preset-swatch-btn' +
          (isActive ? " is-active" : "") +
          '" data-brand-preset="' +
          escapeHtml(preset.hex) +
          '">' +
          '<span class="preset-swatch-chip" style="background-color:' +
          escapeHtml(preset.hex) +
          '"></span>' +
          "<span>" +
          escapeHtml(preset.name) +
          "</span>" +
          "</button>"
        );
      }).join("");
    }

    applyBrandTheme(valid);
  }

  function saveClinicBranding(colorHex) {
    if (!currentUser || currentUser.role !== "admin") {
      showToast("Only Admins can update clinic branding settings.", "error");
      return;
    }
    var valid = normalizeHexColor(colorHex);
    if (!valid) {
      showToast("Please enter a valid 6-digit hex color (e.g. #0f766e).", "error");
      return;
    }
    if (!db.settings) {
      db.settings = {};
    }
    db.settings.brandColor = valid;
    applyBrandTheme(valid);
    syncBrandingInputs(valid);
    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "Clinic Branding Updated",
      "Updated global primary brand color to " + valid.toUpperCase() + ".",
      "INFO"
    );
    autoSaveDatabase();
    showToast("Global portal brand color saved (" + valid.toUpperCase() + ").", "success");
  }

  /* =========================================================
     12C. PATIENT PERSONALIZED HEALTH TREND ANALYTICS (CANVAS API)
     ========================================================= */
  function parsePrescribedMeds(medicationsStr) {
    if (!medicationsStr || typeof medicationsStr !== "string") return [];
    var lines = medicationsStr.split(/\r?\n|;/);
    var parsed = [];
    for (var i = 0; i < lines.length; i++) {
      var raw = lines[i].trim();
      if (!raw) continue;
      raw = raw.replace(/^\d+[\.\)]\s*/, "");
      var dashParts = raw.split(/\s+[—–-]\s+|\s+-\s+/);
      var medName = dashParts[0].trim();
      if (medName) {
        parsed.push(medName);
      }
    }
    return parsed;
  }

  function computeVisitHealthScore(appt, medCount) {
    var text = (
      (appt.reason || "") +
      " " +
      (appt.prescription ? appt.prescription.diagnosis + " " + appt.prescription.notes : "")
    ).toLowerCase();

    var score = 88;
    score -= Math.min(24, medCount * 6);

    var acuteKeywords = ["high fever", "severe", "acute", "infection", "persistent", "pain", "pharyngitis", "cough"];
    for (var i = 0; i < acuteKeywords.length; i++) {
      if (text.indexOf(acuteKeywords[i]) !== -1) {
        score -= 4;
      }
    }

    var positiveKeywords = ["routine", "follow-up", "improving", "monitoring", "mild", "stable", "preventive"];
    for (var j = 0; j < positiveKeywords.length; j++) {
      if (text.indexOf(positiveKeywords[j]) !== -1) {
        score += 4;
      }
    }

    if (appt.status === "Completed" && !appt.prescription) {
      score += 2;
    }

    return Math.max(35, Math.min(98, Math.round(score)));
  }

  function computePatientHealthAnalytics() {
    var visits = db.appointments
      .filter(function (appt) {
        return currentUser && appt.patientUsername === currentUser.username;
      })
      .slice()
      .sort(function (a, b) {
        return String(a.date).localeCompare(String(b.date));
      });

    var medFrequencyMap = {};
    var totalMedsLogged = 0;
    var completedCount = 0;
    var points = [];

    for (var i = 0; i < visits.length; i++) {
      var v = visits[i];
      if (v.status === "Completed") completedCount++;

      var meds = v.prescription ? parsePrescribedMeds(v.prescription.medications) : [];
      totalMedsLogged += meds.length;

      for (var m = 0; m < meds.length; m++) {
        var name = meds[m];
        medFrequencyMap[name] = (medFrequencyMap[name] || 0) + 1;
      }

      var healthScore = computeVisitHealthScore(v, meds.length);
      var dt = parseDateKey(v.date);
      var shortDate = dt
        ? dt.toLocaleDateString("en-US", { month: "short", day: "numeric" })
        : v.date;

      points.push({
        id: v.id,
        date: v.date,
        shortDate: shortDate,
        doctorName: v.doctorName,
        specialty: v.specialty,
        status: v.status,
        reason: v.reason,
        diagnosis: v.prescription ? v.prescription.diagnosis : "Pending Clinical Assessment",
        notes: v.prescription ? v.prescription.notes : v.reason,
        meds: meds,
        medCount: meds.length,
        healthScore: healthScore
      });
    }

    var medFrequencyList = Object.keys(medFrequencyMap)
      .map(function (name) {
        return { name: name, count: medFrequencyMap[name] };
      })
      .sort(function (a, b) {
        return b.count - a.count || a.name.localeCompare(b.name);
      });

    return {
      totalVisits: visits.length,
      completedCount: completedCount,
      totalMedsLogged: totalMedsLogged,
      medFrequencyList: medFrequencyList,
      points: points
    };
  }

  function drawPatientHealthCanvas(analytics) {
    var canvas = document.getElementById("patient-health-canvas");
    if (!canvas || !canvas.getContext) return;

    var wrapper = canvas.parentElement;
    var width = wrapper ? wrapper.clientWidth : 760;
    var height = wrapper ? wrapper.clientHeight : 300;
    if (width <= 0) width = 760;
    if (height <= 0) height = 300;

    var dpr = window.devicePixelRatio || 1;
    canvas.width = Math.floor(width * dpr);
    canvas.height = Math.floor(height * dpr);
    var ctx = canvas.getContext("2d");
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, width, height);

    var points = analytics.points;
    if (!points || points.length === 0) {
      ctx.fillStyle = "#64748b";
      ctx.font = '600 14px "Segoe UI", system-ui, sans-serif';
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText(
        "No consultation records yet — book a visit to generate your personal Health Trend chart.",
        width / 2,
        height / 2
      );
      return;
    }

    var padLeft = 56;
    var padRight = 56;
    var padTop = 30;
    var padBottom = 48;
    var chartW = Math.max(140, width - padLeft - padRight);
    var chartH = Math.max(100, height - padTop - padBottom);

    var maxMeds = 3;
    for (var i = 0; i < points.length; i++) {
      if (points[i].medCount > maxMeds) maxMeds = points[i].medCount;
    }
    maxMeds = Math.max(4, maxMeds + 1);

    // Horizontal gridlines for Health Trend Index (0..100)
    var gridSteps = 4;
    ctx.font = '11.5px "IBM Plex Mono", Consolas, monospace';
    for (var s = 0; s <= gridSteps; s++) {
      var pct = (100 / gridSteps) * s;
      var gy = padTop + chartH - (pct / 100) * chartH;

      ctx.strokeStyle = "#e2e8f0";
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(padLeft, gy);
      ctx.lineTo(padLeft + chartW, gy);
      ctx.stroke();

      ctx.fillStyle = "#64748b";
      ctx.textAlign = "right";
      ctx.textBaseline = "middle";
      ctx.fillText(String(Math.round(pct)), padLeft - 10, gy);

      var medTick = Math.round((maxMeds / gridSteps) * s);
      ctx.textAlign = "left";
      ctx.fillText(medTick + "m", padLeft + chartW + 10, gy);
    }

    var slotW = chartW / points.length;
    var barW = Math.min(48, Math.max(18, slotW * 0.36));
    var accentColor = getBrandColor();
    var coords = [];

    // Draw Prescribed Medications per Visit bars (amber)
    for (var b = 0; b < points.length; b++) {
      var pt = points[b];
      var cx = padLeft + slotW * b + slotW / 2;
      var scoreY = padTop + chartH - (pt.healthScore / 100) * chartH;
      coords.push({ x: cx, y: scoreY, pt: pt });

      if (pt.medCount > 0) {
        var barH = (pt.medCount / maxMeds) * chartH;
        var barY = padTop + chartH - barH;
        var barX = cx - barW / 2;

        ctx.fillStyle = "rgba(217, 119, 6, 0.24)";
        ctx.strokeStyle = "#d97706";
        ctx.lineWidth = 1.25;
        ctx.beginPath();
        if (ctx.roundRect) {
          ctx.roundRect(barX, barY, barW, barH, [4, 4, 0, 0]);
        } else {
          ctx.rect(barX, barY, barW, barH);
        }
        ctx.fill();
        ctx.stroke();

        ctx.fillStyle = "#b45309";
        ctx.font = '600 11px "IBM Plex Mono", Consolas, monospace';
        ctx.textAlign = "center";
        ctx.textBaseline = "top";
        ctx.fillText(pt.medCount + " med" + (pt.medCount === 1 ? "" : "s"), cx, Math.min(padTop + chartH - 14, barY + 4));
      }

      // X-axis date label
      ctx.fillStyle = "#475569";
      ctx.font = '600 12px "Segoe UI", system-ui, sans-serif';
      ctx.textAlign = "center";
      ctx.textBaseline = "top";
      ctx.fillText(pt.shortDate, cx, padTop + chartH + 12);
    }

    // Draw translucent area fill under Health Trend line
    var accentRgb = hexToRgb(accentColor);
    ctx.fillStyle = "rgba(" + accentRgb.r + ", " + accentRgb.g + ", " + accentRgb.b + ", 0.12)";
    ctx.beginPath();
    ctx.moveTo(coords[0].x, padTop + chartH);
    for (var a = 0; a < coords.length; a++) {
      ctx.lineTo(coords[a].x, coords[a].y);
    }
    ctx.lineTo(coords[coords.length - 1].x, padTop + chartH);
    ctx.closePath();
    ctx.fill();

    // Draw Health Trend line
    ctx.strokeStyle = accentColor;
    ctx.lineWidth = 2.75;
    ctx.lineJoin = "round";
    ctx.beginPath();
    for (var l = 0; l < coords.length; l++) {
      if (l === 0) {
        ctx.moveTo(coords[l].x, coords[l].y);
      } else {
        ctx.lineTo(coords[l].x, coords[l].y);
      }
    }
    ctx.stroke();

    // Draw data nodes & Health Index annotations
    for (var n = 0; n < coords.length; n++) {
      var node = coords[n];
      ctx.fillStyle = "#ffffff";
      ctx.strokeStyle = accentColor;
      ctx.lineWidth = 2.5;
      ctx.beginPath();
      ctx.arc(node.x, node.y, 5, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();

      ctx.fillStyle = "#0f172a";
      ctx.font = '700 12px "IBM Plex Mono", Consolas, monospace';
      ctx.textAlign = "center";
      ctx.textBaseline = "bottom";
      ctx.fillText(String(node.pt.healthScore), node.x, node.y - 9);
    }
  }

  function renderPatientHealthAnalytics() {
    var analytics = computePatientHealthAnalytics();

    document.getElementById("patient-kpi-visits").textContent = String(analytics.totalVisits);
    document.getElementById("patient-kpi-visits-meta").textContent =
      analytics.completedCount + " completed consultations";

    document.getElementById("patient-kpi-meds").textContent = String(analytics.totalMedsLogged);
    document.getElementById("patient-kpi-meds-meta").textContent =
      analytics.medFrequencyList.length + " distinct medications";

    var scoreEl = document.getElementById("patient-kpi-score");
    var scoreMetaEl = document.getElementById("patient-kpi-score-meta");
    if (analytics.points.length > 0) {
      var latest = analytics.points[analytics.points.length - 1];
      var prev = analytics.points.length > 1 ? analytics.points[analytics.points.length - 2] : null;
      scoreEl.textContent = latest.healthScore + " / 100";
      if (prev) {
        var delta = latest.healthScore - prev.healthScore;
        scoreMetaEl.textContent =
          (delta >= 0 ? "+" : "") + delta + " pts vs prior visit (" + prev.shortDate + ")";
      } else {
        scoreMetaEl.textContent = "Baseline established on " + latest.shortDate;
      }
    } else {
      scoreEl.textContent = "—";
      scoreMetaEl.textContent = "No visits recorded yet";
    }

    var topMedEl = document.getElementById("patient-kpi-top-med");
    var topMedMetaEl = document.getElementById("patient-kpi-top-med-meta");
    if (analytics.medFrequencyList.length > 0) {
      var topMed = analytics.medFrequencyList[0];
      topMedEl.textContent = topMed.name;
      topMedEl.title = topMed.name;
      topMedMetaEl.textContent = "Prescribed " + topMed.count + (topMed.count === 1 ? " time" : " times");
    } else {
      topMedEl.textContent = "None";
      topMedMetaEl.textContent = "0 prescriptions";
    }

    drawPatientHealthCanvas(analytics);

    // Medication Frequency Breakdown
    var freqEl = document.getElementById("patient-med-frequency");
    if (analytics.medFrequencyList.length === 0) {
      freqEl.innerHTML =
        '<div class="empty-state">No prescribed medications logged yet. Completed E-Prescriptions will populate medication frequency automatically.</div>';
    } else {
      var maxCount = analytics.medFrequencyList[0].count || 1;
      freqEl.innerHTML = analytics.medFrequencyList
        .map(function (item) {
          var widthPct = Math.max(12, Math.round((item.count / maxCount) * 100));
          return (
            '<div class="med-freq-row">' +
            '<div class="med-freq-header">' +
            '<span class="med-freq-name">' +
            escapeHtml(item.name) +
            "</span>" +
            '<span class="med-freq-count tabular-nums">' +
            item.count +
            (item.count === 1 ? " prescription" : " prescriptions") +
            "</span>" +
            "</div>" +
            '<div class="med-freq-bar-track">' +
            '<div class="med-freq-bar-fill" style="width:' +
            widthPct +
            '%"></div>' +
            "</div>" +
            "</div>"
          );
        })
        .join("");
    }

    // Clinical Notes & Timeline
    var timelineEl = document.getElementById("patient-clinical-timeline");
    if (analytics.points.length === 0) {
      timelineEl.innerHTML =
        '<div class="empty-state">No consultation history found. Book an appointment to start building your personal clinical timeline.</div>';
    } else {
      timelineEl.innerHTML = analytics.points
        .slice()
        .reverse()
        .map(function (pt) {
          var statusClass = pt.status === "Completed" ? "status-success" : "status-warning";
          return (
            '<article class="clinical-timeline-item">' +
            '<div class="clinical-timeline-head">' +
            "<strong>" +
            escapeHtml(pt.date) +
            " — " +
            escapeHtml(pt.doctorName) +
            "</strong>" +
            '<span class="status-label ' +
            statusClass +
            ' tabular-nums">Index ' +
            pt.healthScore +
            " · " +
            pt.medCount +
            " med" +
            (pt.medCount === 1 ? "" : "s") +
            "</span>" +
            "</div>" +
            '<div class="clinical-timeline-notes"><strong>Diagnosis:</strong> ' +
            escapeHtml(pt.diagnosis) +
            "</div>" +
            '<div class="clinical-timeline-notes"><strong>Notes:</strong> ' +
            escapeHtml(pt.notes) +
            "</div>" +
            "</article>"
          );
        })
        .join("");
    }

    renderMedicationReminders();
    renderPatientBmiTracker();
    renderPatientVitalsLogger();
    renderPatientDocuments();
  }

  /* =========================================================
     12D. DEVICE CAMERA DOCUMENT SCANNER & LAB REPORTS
     ========================================================= */
  var activeCameraStream = null;
  var pendingScannedDocument = null;

  function stopCameraStream() {
    if (activeCameraStream) {
      var tracks = activeCameraStream.getTracks();
      for (var i = 0; i < tracks.length; i++) {
        tracks[i].stop();
      }
      activeCameraStream = null;
    }
    var videoEl = document.getElementById("camera-stream-video");
    if (videoEl) {
      videoEl.srcObject = null;
      videoEl.classList.add("hidden");
    }
  }

  function resetDocumentScanModalState() {
    stopCameraStream();
    pendingScannedDocument = null;
    document.getElementById("document-scan-form").reset();
    document.getElementById("doc-scan-date").value = toLocalDateKey(new Date());
    document.getElementById("doc-scan-preview-img").classList.add("hidden");
    document.getElementById("doc-scan-preview-img").removeAttribute("src");
    document.getElementById("doc-scan-preview-pdf").classList.add("hidden");
    document.getElementById("camera-empty-stage").classList.remove("hidden");
    document.getElementById("btn-capture-photo").classList.add("hidden");
    document.getElementById("btn-retake-photo").classList.add("hidden");
    document.getElementById("btn-start-camera").classList.remove("hidden");
    document.getElementById("btn-save-scanned-doc").disabled = true;
    var alertEl = document.getElementById("camera-status-alert");
    alertEl.classList.add("hidden");
    alertEl.textContent = "";
  }

  function startDeviceCamera() {
    stopCameraStream();
    var alertEl = document.getElementById("camera-status-alert");
    alertEl.classList.add("hidden");

    if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) {
      alertEl.textContent =
        "Live camera preview is unavailable in this browser context. Use 'Choose Image / PDF File' below to capture via your device camera or select a scanned report.";
      alertEl.classList.remove("hidden");
      return;
    }

    navigator.mediaDevices
      .getUserMedia({ video: { facingMode: { ideal: "environment" } }, audio: false })
      .then(function (stream) {
        activeCameraStream = stream;
        var videoEl = document.getElementById("camera-stream-video");
        videoEl.srcObject = stream;
        videoEl.classList.remove("hidden");
        document.getElementById("doc-scan-preview-img").classList.add("hidden");
        document.getElementById("doc-scan-preview-pdf").classList.add("hidden");
        document.getElementById("camera-empty-stage").classList.add("hidden");
        document.getElementById("btn-start-camera").classList.add("hidden");
        document.getElementById("btn-retake-photo").classList.add("hidden");
        document.getElementById("btn-capture-photo").classList.remove("hidden");
      })
      .catch(function (err) {
        alertEl.textContent =
          "Camera permission denied or no camera detected (" +
          err.message +
          "). Use 'Choose Image / PDF File' below to attach a photo or scanned lab report.";
        alertEl.classList.remove("hidden");
      });
  }

  function compressImageToJpegDataUrl(sourceEl, srcWidth, srcHeight) {
    var maxDim = 1200;
    var w = srcWidth || 800;
    var h = srcHeight || 600;
    if (w > maxDim || h > maxDim) {
      if (w >= h) {
        h = Math.round((h * maxDim) / w);
        w = maxDim;
      } else {
        w = Math.round((w * maxDim) / h);
        h = maxDim;
      }
    }
    var offscreen = document.createElement("canvas");
    offscreen.width = w;
    offscreen.height = h;
    var ctx = offscreen.getContext("2d");
    ctx.drawImage(sourceEl, 0, 0, w, h);
    return offscreen.toDataURL("image/jpeg", 0.82);
  }

  function applyCapturedDocumentPreview(dataUrl, mimeType, fileName) {
    stopCameraStream();
    pendingScannedDocument = {
      dataUrl: dataUrl,
      mimeType: mimeType,
      fileName: fileName || "scanned-document.jpg"
    };

    document.getElementById("camera-empty-stage").classList.add("hidden");
    document.getElementById("btn-capture-photo").classList.add("hidden");
    document.getElementById("btn-start-camera").classList.add("hidden");
    document.getElementById("btn-retake-photo").classList.remove("hidden");
    document.getElementById("btn-save-scanned-doc").disabled = false;

    if (mimeType === "application/pdf") {
      document.getElementById("doc-scan-preview-img").classList.add("hidden");
      document.getElementById("doc-scan-preview-pdf").classList.remove("hidden");
      document.getElementById("doc-scan-pdf-name").textContent = fileName || "Lab-Report.pdf";
    } else {
      document.getElementById("doc-scan-preview-pdf").classList.add("hidden");
      var imgEl = document.getElementById("doc-scan-preview-img");
      imgEl.src = dataUrl;
      imgEl.classList.remove("hidden");
    }
  }

  function capturePhotoFromCamera() {
    var videoEl = document.getElementById("camera-stream-video");
    if (!videoEl || !videoEl.videoWidth || !videoEl.videoHeight) {
      showToast("Camera feed is still initializing. Try again in a moment.", "warning");
      return;
    }
    var dataUrl = compressImageToJpegDataUrl(videoEl, videoEl.videoWidth, videoEl.videoHeight);
    applyCapturedDocumentPreview(dataUrl, "image/jpeg", "camera-scan-" + Date.now() + ".jpg");
    showToast("Document photo captured.", "success");
  }

  function handleDocumentFilePicked(e) {
    var file = e.target.files && e.target.files[0];
    if (!file) return;

    if (file.type === "application/pdf") {
      if (file.size > 2.5 * 1024 * 1024) {
        showToast("PDF file exceeds 2.5 MB offline storage limit.", "error");
        return;
      }
      var pdfReader = new FileReader();
      pdfReader.onload = function (ev) {
        applyCapturedDocumentPreview(ev.target.result, "application/pdf", file.name);
        if (!document.getElementById("doc-scan-title").value.trim()) {
          document.getElementById("doc-scan-title").value = file.name.replace(/\.pdf$/i, "");
        }
      };
      pdfReader.readAsDataURL(file);
      return;
    }

    if (file.type && file.type.indexOf("image/") === 0) {
      var imgReader = new FileReader();
      imgReader.onload = function (ev) {
        var tempImg = new Image();
        tempImg.onload = function () {
          var compressed = compressImageToJpegDataUrl(tempImg, tempImg.naturalWidth, tempImg.naturalHeight);
          applyCapturedDocumentPreview(compressed, "image/jpeg", file.name);
          if (!document.getElementById("doc-scan-title").value.trim()) {
            document.getElementById("doc-scan-title").value = file.name.replace(/\.[^.]+$/, "");
          }
        };
        tempImg.onerror = function () {
          showToast("Could not decode the selected image file.", "error");
        };
        tempImg.src = ev.target.result;
      };
      imgReader.readAsDataURL(file);
      return;
    }

    showToast("Please select a valid image or PDF document.", "error");
  }

  function openDocumentScanModal(autoStartCamera) {
    resetDocumentScanModalState();
    openModal("modal-document-scan");
    if (autoStartCamera) {
      startDeviceCamera();
    } else {
      var fileInput = document.getElementById("doc-scan-file-input");
      if (fileInput) {
        fileInput.value = "";
        fileInput.click();
      }
    }
  }

  function handleDocumentScanSubmit(e) {
    e.preventDefault();
    if (!pendingScannedDocument) {
      showToast("Please capture a photo or select a scanned document first.", "error");
      return;
    }
    var title = document.getElementById("doc-scan-title").value.trim();
    var category = document.getElementById("doc-scan-category").value;
    var reportDate = document.getElementById("doc-scan-date").value;
    var notes = document.getElementById("doc-scan-notes").value.trim();

    if (!title || !reportDate) {
      showToast("Document Title and Report Date are required.", "error");
      return;
    }

    if (!Array.isArray(db.patientDocuments)) {
      db.patientDocuments = [];
    }

    db.patientDocuments.unshift({
      id: "pdoc-" + Date.now(),
      patientUsername: currentUser.username,
      patientName: currentUser.fullName,
      title: title,
      category: category,
      reportDate: reportDate,
      notes: notes,
      mimeType: pendingScannedDocument.mimeType,
      fileName: pendingScannedDocument.fileName,
      dataUrl: pendingScannedDocument.dataUrl,
      uploadedAt: new Date().toISOString()
    });

    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "Lab Report / Document Uploaded",
      "Saved '" + title + "' (" + category + ", dated " + reportDate + ").",
      "INFO"
    );
    autoSaveDatabase();
    stopCameraStream();
    closeModal("modal-document-scan");
    renderPatientDocuments();
    showToast("Document saved to your health history.", "success");
  }

  function renderPatientDocuments() {
    var container = document.getElementById("patient-documents-list");
    if (!container) return;
    if (!Array.isArray(db.patientDocuments)) {
      db.patientDocuments = [];
    }

    var docs = db.patientDocuments.filter(function (d) {
      return currentUser && d.patientUsername === currentUser.username;
    });

    if (docs.length === 0) {
      container.innerHTML =
        '<div class="empty-state">No scanned documents or historical lab reports uploaded yet. Click "Scan with Device Camera" or "Upload File / Photo" above to attach one.</div>';
      return;
    }

    container.innerHTML = docs
      .map(function (doc) {
        var thumbHtml =
          doc.mimeType === "application/pdf"
            ? '<div class="document-pdf-badge"><span>PDF Document</span><span class="text-muted-sm">' +
              escapeHtml(doc.fileName || "Report.pdf") +
              "</span></div>"
            : '<img src="' +
              escapeHtml(doc.dataUrl) +
              '" alt="' +
              escapeHtml(doc.title) +
              '" referrerpolicy="no-referrer" />';

        return (
          '<article class="document-card">' +
          '<div class="document-thumb-frame">' +
          thumbHtml +
          "</div>" +
          "<div>" +
          '<div class="document-meta-title">' +
          escapeHtml(doc.title) +
          "</div>" +
          '<div class="document-meta-sub tabular-nums">' +
          escapeHtml(doc.category) +
          " · " +
          escapeHtml(doc.reportDate) +
          "</div>" +
          (doc.notes
            ? '<div class="document-meta-sub">' + escapeHtml(doc.notes) + "</div>"
            : "") +
          "</div>" +
          '<div class="document-card-actions">' +
          '<button type="button" class="btn btn-outline btn-sm" data-view-pdoc="' +
          escapeHtml(doc.id) +
          '">View / Print</button>' +
          '<button type="button" class="btn btn-danger-outline btn-sm" data-delete-pdoc="' +
          escapeHtml(doc.id) +
          '">Remove</button>' +
          "</div>" +
          "</article>"
        );
      })
      .join("");
  }

  function openPrintablePatientDocument(docId) {
    var doc = findById(db.patientDocuments || [], docId);
    if (!doc) return;
    var titleEl = document.getElementById("modal-print-title");
    if (titleEl) titleEl.textContent = "Scanned Document & Lab Report";

    var bodyHtml =
      doc.mimeType === "application/pdf"
        ? '<div class="inline-alert inline-alert-info">PDF Attachment: <strong>' +
          escapeHtml(doc.fileName || doc.title) +
          '</strong> — <a href="' +
          escapeHtml(doc.dataUrl) +
          '" download="' +
          escapeHtml(doc.fileName || "lab-report.pdf") +
          '">Download PDF Copy</a></div>'
        : '<img src="' +
          escapeHtml(doc.dataUrl) +
          '" alt="' +
          escapeHtml(doc.title) +
          '" class="printable-doc-image" />';

    document.getElementById("printable-document").innerHTML =
      '<div class="invoice-top">' +
      '<div><div class="invoice-clinic-name">Danial-Medical-Center — Patient Health Record</div>' +
      '<div class="text-muted-sm">Scanned Paper Document / Historical Lab Report</div></div>' +
      '<div class="invoice-meta"><strong>' +
      escapeHtml(doc.category.toUpperCase()) +
      "</strong><br>Report Date: " +
      escapeHtml(doc.reportDate) +
      "<br>Uploaded: " +
      escapeHtml(formatDateTime(doc.uploadedAt)) +
      "</div></div>" +
      '<div class="invoice-party-grid">' +
      "<div><strong>Patient:</strong> " +
      escapeHtml(doc.patientName) +
      "</div>" +
      "<div><strong>Document Title:</strong> " +
      escapeHtml(doc.title) +
      "</div>" +
      "</div>" +
      (doc.notes
        ? '<div class="appointment-rx-preview"><strong>Clinical Notes:</strong> ' +
          escapeHtml(doc.notes) +
          "</div>"
        : "") +
      bodyHtml +
      '<div class="invoice-footer-note">Stored securely in Danial-Medical-Center offline patient records.</div>';

    openModal("modal-print");
  }

  function deletePatientDocument(docId) {
    if (!Array.isArray(db.patientDocuments)) return;
    var idx = -1;
    for (var i = 0; i < db.patientDocuments.length; i++) {
      if (db.patientDocuments[i].id === docId && db.patientDocuments[i].patientUsername === currentUser.username) {
        idx = i;
        break;
      }
    }
    if (idx === -1) return;
    var removed = db.patientDocuments.splice(idx, 1)[0];
    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "Document Removed",
      "Removed '" + removed.title + "' from personal health records.",
      "WARNING"
    );
    autoSaveDatabase();
    renderPatientDocuments();
    showToast("Removed " + removed.title + ".", "warning");
  }

  function openPrintableFullHealthRecords() {
    if (!isPatientRole(currentUser)) return;

    var analytics = computePatientHealthAnalytics();
    var visits = db.appointments
      .filter(function (appt) {
        return appt.patientUsername === currentUser.username;
      })
      .slice()
      .sort(function (a, b) {
        return String(b.date).localeCompare(String(a.date));
      });

    var docs = (db.patientDocuments || []).filter(function (d) {
      return d.patientUsername === currentUser.username;
    });

    var reminders = getPatientReminderSchedules();
    var reminderPref = getPatientReminderPref();

    var latestScore =
      analytics.points.length > 0 ? analytics.points[analytics.points.length - 1].healthScore + " / 100" : "—";

    var bmiRecords = getPatientBmiRecords();
    var latestBmiRecord = bmiRecords.length > 0 ? bmiRecords[bmiRecords.length - 1] : null;
    var latestBmiDisplay = latestBmiRecord
      ? latestBmiRecord.bmi.toFixed(1) + " (" + getBmiCategoryInfo(latestBmiRecord.bmi).label + ")"
      : "—";

    var vitalsRecords = getPatientVitalsRecords();
    var latestVitalRecord = vitalsRecords.length > 0 ? vitalsRecords[vitalsRecords.length - 1] : null;
    var latestVitalsDisplay = latestVitalRecord
      ? latestVitalRecord.systolic + "/" + latestVitalRecord.diastolic + " mmHg · " + latestVitalRecord.heartRate + " BPM"
      : "—";

    var chartImageHtml = "";
    var canvas = document.getElementById("patient-health-canvas");
    if (canvas && analytics.points.length > 0) {
      try {
        var chartDataUrl = canvas.toDataURL("image/png");
        if (chartDataUrl && chartDataUrl.indexOf("data:image/png") === 0) {
          chartImageHtml =
            '<div class="full-record-section">' +
            '<h4 class="full-record-heading">Health Trend Trajectory</h4>' +
            '<img src="' +
            escapeHtml(chartDataUrl) +
            '" alt="Personal Health Trend Chart" class="full-record-chart-img" />' +
            "</div>";
        }
      } catch (e) {
        /* ignore canvas export errors */
      }
    }

    var bmiChartImageHtml = "";
    var bmiCanvas = document.getElementById("patient-bmi-canvas");
    if (bmiCanvas && bmiRecords.length > 0) {
      try {
        var bmiDataUrl = bmiCanvas.toDataURL("image/png");
        if (bmiDataUrl && bmiDataUrl.indexOf("data:image/png") === 0) {
          bmiChartImageHtml =
            '<div class="full-record-section">' +
            '<h4 class="full-record-heading">Body Mass Index (BMI) Trajectory (' +
            escapeHtml(latestBmiDisplay) +
            ")</h4>" +
            '<img src="' +
            escapeHtml(bmiDataUrl) +
            '" alt="Personal BMI Trend Chart" class="full-record-chart-img" />' +
            "</div>";
        }
      } catch (e) {
        /* ignore canvas export errors */
      }
    }

    var vitalsChartImageHtml = "";
    var vitalsCanvas = document.getElementById("patient-vitals-canvas");
    if (vitalsCanvas && vitalsRecords.length > 0) {
      try {
        var vitalsDataUrl = vitalsCanvas.toDataURL("image/png");
        if (vitalsDataUrl && vitalsDataUrl.indexOf("data:image/png") === 0) {
          vitalsChartImageHtml =
            '<div class="full-record-section">' +
            '<h4 class="full-record-heading">Blood Pressure &amp; Heart Rate Trajectory (' +
            escapeHtml(latestVitalsDisplay) +
            ")</h4>" +
            '<img src="' +
            escapeHtml(vitalsDataUrl) +
            '" alt="Personal Blood Pressure and Heart Rate Trend Chart" class="full-record-chart-img" />' +
            "</div>";
        }
      } catch (e) {
        /* ignore canvas export errors */
      }
    }

    var diagnosesRows = visits
      .map(function (v) {
        var rx = v.prescription;
        return (
          "<tr>" +
          '<td class="mono tabular-nums">' +
          escapeHtml(v.date) +
          "<br>" +
          escapeHtml(v.time) +
          "</td>" +
          "<td><strong>" +
          escapeHtml(v.doctorName) +
          "</strong><br>" +
          escapeHtml(v.specialty) +
          "</td>" +
          "<td>" +
          escapeHtml(v.status) +
          "</td>" +
          "<td><strong>" +
          escapeHtml(rx ? rx.diagnosis : "Pending Assessment") +
          "</strong><br>" +
          escapeHtml(v.reason || "—") +
          (rx && rx.notes ? "<br><em>Advice: " + escapeHtml(rx.notes) + "</em>" : "") +
          (rx && rx.followUp ? "<br>Follow-up: " + escapeHtml(rx.followUp) : "") +
          "</td>" +
          "</tr>"
        );
      })
      .join("");

    var diagnosesSectionHtml =
      '<div class="full-record-section">' +
      '<h4 class="full-record-heading">Diagnoses &amp; Consultation History (' +
      visits.length +
      ")</h4>" +
      (visits.length === 0
        ? '<p class="text-muted-sm">No clinic consultations or diagnoses recorded yet.</p>'
        : '<table class="data-table"><thead><tr><th>Date &amp; Slot</th><th>Specialist</th><th>Status</th><th>Clinical Diagnosis, Symptoms &amp; Notes</th></tr></thead><tbody>' +
          diagnosesRows +
          "</tbody></table>") +
      "</div>";

    var medFreqRows = analytics.medFrequencyList
      .map(function (item) {
        return (
          "<tr><td>" +
          escapeHtml(item.name) +
          '</td><td class="text-right mono tabular-nums">' +
          item.count +
          (item.count === 1 ? " prescription" : " prescriptions") +
          "</td></tr>"
        );
      })
      .join("");

    var prescribedRxItems = visits
      .filter(function (v) {
        return Boolean(v.prescription && v.prescription.medications);
      })
      .map(function (v) {
        return (
          '<div class="appointment-rx-preview">' +
          "<strong>" +
          escapeHtml(v.date) +
          " — " +
          escapeHtml(v.prescription.diagnosis) +
          "</strong> (" +
          escapeHtml(v.prescription.prescribedBy || v.doctorName) +
          ")<br>" +
          escapeHtml(v.prescription.medications).replace(/\n/g, "<br>") +
          "</div>"
        );
      })
      .join("");

    var reminderRows = reminders
      .map(function (r) {
        return (
          "<tr><td><strong>" +
          escapeHtml(r.medicationName) +
          "</strong></td><td>" +
          escapeHtml(r.dosage || "—") +
          '</td><td class="mono tabular-nums">' +
          escapeHtml(formatTimeHHMM(r.timeHHMM)) +
          "</td><td>" +
          (r.active ? (reminderPref.enabled ? "Active" : "Scheduled (Alerts Off)") : "Paused") +
          "</td></tr>"
        );
      })
      .join("");

    var medicationSectionHtml =
      '<div class="full-record-section">' +
      '<h4 class="full-record-heading">Medication History &amp; Prescription Log</h4>' +
      (analytics.medFrequencyList.length === 0
        ? '<p class="text-muted-sm">No prescribed medications recorded yet.</p>'
        : '<table class="data-table"><thead><tr><th>Prescribed Medication</th><th class="text-right">Frequency</th></tr></thead><tbody>' +
          medFreqRows +
          "</tbody></table>" +
          prescribedRxItems) +
      (reminders.length > 0
        ? '<h4 class="full-record-heading">Configured Medication Reminder Schedule</h4>' +
          '<table class="data-table"><thead><tr><th>Medication</th><th>Dosage / Note</th><th>Scheduled Time</th><th>State</th></tr></thead><tbody>' +
          reminderRows +
          "</tbody></table>"
        : "") +
      "</div>";

    var docsHtml =
      docs.length === 0
        ? '<p class="text-muted-sm">No scanned paper documents or lab reports uploaded yet.</p>'
        : '<div class="full-record-doc-grid">' +
          docs
            .map(function (doc) {
              var mediaHtml =
                doc.mimeType === "application/pdf"
                  ? '<div class="inline-alert inline-alert-info">Attached PDF File: <strong>' +
                    escapeHtml(doc.fileName || doc.title) +
                    "</strong></div>"
                  : '<img src="' + escapeHtml(doc.dataUrl) + '" alt="' + escapeHtml(doc.title) + '" />';
              return (
                '<div class="full-record-doc-item">' +
                "<div><strong>" +
                escapeHtml(doc.title) +
                '</strong><div class="text-muted-sm">' +
                escapeHtml(doc.category) +
                " · Report Date: " +
                escapeHtml(doc.reportDate) +
                "</div>" +
                (doc.notes ? '<div class="text-muted-sm">Notes: ' + escapeHtml(doc.notes) + "</div>" : "") +
                "</div>" +
                mediaHtml +
                "</div>"
              );
            })
            .join("") +
          "</div>";

    var documentsSectionHtml =
      '<div class="full-record-section">' +
      '<h4 class="full-record-heading">Stored Documents &amp; Historical Lab Reports (' +
      docs.length +
      ")</h4>" +
      docsHtml +
      "</div>";

    var modalTitleEl = document.getElementById("modal-print-title");
    if (modalTitleEl) {
      modalTitleEl.textContent = "Comprehensive Patient Health Record (PDF Ready)";
    }

    document.getElementById("printable-document").innerHTML =
      '<div class="invoice-top">' +
      '<div><div class="invoice-clinic-name">Danial-Medical-Center — Comprehensive Health Record</div>' +
      '<div class="text-muted-sm">Sector F-10 Markaz, Islamabad · Printable Patient Medical Dossier</div></div>' +
      '<div class="invoice-meta"><strong>FULL HEALTH RECORD</strong><br>Record ID: <span class="mono">MEDREC-' +
      String(Date.now()).slice(-6) +
      "</span><br>Generated: " +
      escapeHtml(formatDateTime(new Date().toISOString())) +
      "</div></div>" +
      '<div class="invoice-party-grid">' +
      "<div><strong>Patient Name:</strong> " +
      escapeHtml(currentUser.fullName) +
      "<br><strong>Account Username:</strong> " +
      escapeHtml(currentUser.username) +
      "</div>" +
      "<div><strong>Contact Phone:</strong> " +
      escapeHtml(currentUser.phone || "Not provided") +
      "<br><strong>Membership Tier:</strong> " +
      (currentUser.role === "patient" ? "Registered Member (10% Benefit)" : "Guest Patient") +
      "</div></div>" +
      '<div class="full-record-kpis">' +
      '<div class="full-record-kpi"><span>Total Consultations</span><strong class="tabular-nums">' +
      analytics.totalVisits +
      "</strong></div>" +
      '<div class="full-record-kpi"><span>Latest Health Index</span><strong class="tabular-nums">' +
      escapeHtml(latestScore) +
      "</strong></div>" +
      '<div class="full-record-kpi"><span>Medications Logged</span><strong class="tabular-nums">' +
      analytics.totalMedsLogged +
      "</strong></div>" +
      '<div class="full-record-kpi"><span>Stored Lab Reports</span><strong class="tabular-nums">' +
      docs.length +
      "</strong></div>" +
      '<div class="full-record-kpi"><span>Latest BMI</span><strong class="tabular-nums">' +
      escapeHtml(latestBmiDisplay) +
      "</strong></div>" +
      '<div class="full-record-kpi"><span>Latest Vitals</span><strong class="tabular-nums">' +
      escapeHtml(latestVitalsDisplay) +
      "</strong></div></div>" +
      chartImageHtml +
      bmiChartImageHtml +
      vitalsChartImageHtml +
      diagnosesSectionHtml +
      medicationSectionHtml +
      documentsSectionHtml +
      '<div class="invoice-footer-note">Confidential medical record exported from Danial-Medical-Center offline portal. Use your browser Print dialog and select "Save as PDF" to export.</div>';

    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "Full Health Record Exported",
      "Generated printable comprehensive PDF health report (" +
        visits.length +
        " visits, " +
        docs.length +
        " documents).",
      "INFO"
    );
    autoSaveDatabase();
    openModal("modal-print");
  }

  /* =========================================================
     12E. PATIENT MEDICATION REMINDERS & SCHEDULED ALERTS
     ========================================================= */
  var medicationReminderTimerId = null;
  var activeDueReminders = [];

  function isPatientRole(user) {
    return Boolean(user && (user.role === "patient" || user.role === "guest"));
  }

  function getPatientReminderPref() {
    ensureMedicationRemindersSchema();
    if (!currentUser) return { enabled: false };
    var prefs = db.medicationReminders.preferences;
    if (!prefs[currentUser.username] || typeof prefs[currentUser.username] !== "object") {
      prefs[currentUser.username] = { enabled: false };
    }
    return prefs[currentUser.username];
  }

  function getPatientReminderSchedules() {
    ensureMedicationRemindersSchema();
    if (!currentUser) return [];
    return db.medicationReminders.schedules
      .filter(function (s) {
        return s.patientUsername === currentUser.username;
      })
      .slice()
      .sort(function (a, b) {
        return String(a.timeHHMM).localeCompare(String(b.timeHHMM));
      });
  }

  function formatTimeHHMM(hhmm) {
    if (!hhmm || typeof hhmm !== "string") return "—";
    var parts = hhmm.split(":");
    if (parts.length < 2) return hhmm;
    var h = parseInt(parts[0], 10);
    var m = parseInt(parts[1], 10);
    if (isNaN(h) || isNaN(m)) return hhmm;
    var suffix = h >= 12 ? "PM" : "AM";
    var h12 = h % 12;
    if (h12 === 0) h12 = 12;
    return (h12 < 10 ? "0" : "") + h12 + ":" + (m < 10 ? "0" : "") + m + " " + suffix;
  }

  function getCurrentLocalHHMM() {
    var now = new Date();
    var h = now.getHours();
    var m = now.getMinutes();
    return (h < 10 ? "0" : "") + h + ":" + (m < 10 ? "0" : "") + m;
  }

  function dispatchBrowserNotification(title, body, tag) {
    if (typeof window === "undefined" || !("Notification" in window)) return false;
    if (window.Notification.permission !== "granted") return false;
    try {
      new window.Notification(title, {
        body: body,
        tag: tag || "margalla-medhub-reminder"
      });
      return true;
    } catch (e) {
      return false;
    }
  }

  function getNotificationPermissionDescription(enabled) {
    if (!enabled) {
      return "Reminders are currently turned off. Toggle the switch on to receive scheduled dose alerts.";
    }
    if (typeof window === "undefined" || !("Notification" in window)) {
      return "Local badge alerts active (browser desktop notifications are not supported in this browser).";
    }
    if (window.Notification.permission === "granted") {
      return "Browser notifications & local badge alerts are active for scheduled medication times.";
    }
    if (window.Notification.permission === "denied") {
      return "Local badge alerts active (browser notifications are blocked in site settings).";
    }
    return "Local badge alerts active. Grant browser notification permission if prompted for desktop alerts.";
  }

  function triggerMedicationReminderAlert(sched, isTest) {
    if (!sched) return;
    var exists = false;
    for (var i = 0; i < activeDueReminders.length; i++) {
      if (activeDueReminders[i].id === sched.id) {
        activeDueReminders[i].triggeredAt = new Date().toISOString();
        activeDueReminders[i].isTest = Boolean(isTest);
        exists = true;
        break;
      }
    }
    if (!exists) {
      activeDueReminders.unshift({
        id: sched.id,
        medicationName: sched.medicationName,
        dosage: sched.dosage || "",
        timeHHMM: sched.timeHHMM,
        isTest: Boolean(isTest),
        triggeredAt: new Date().toISOString()
      });
    }

    var bodyText =
      "Time to take " +
      sched.medicationName +
      (sched.dosage ? " (" + sched.dosage + ")" : "") +
      " — scheduled for " +
      formatTimeHHMM(sched.timeHHMM) +
      ".";

    dispatchBrowserNotification(
      "Danial-Medical-Center — Medication Reminder",
      bodyText,
      "med-rem-" + sched.id + "-" + toLocalDateKey(new Date())
    );

    renderMedicationReminderAlerts();
    if (activeSection === "patient-health") {
      renderMedicationReminders();
    }
    showToast("Medication Reminder: " + sched.medicationName + " (" + formatTimeHHMM(sched.timeHHMM) + ")", "warning");
  }

  function checkScheduledMedicationReminders() {
    if (!isPatientRole(currentUser)) return;
    var pref = getPatientReminderPref();
    if (!pref.enabled) return;

    var todayKey = toLocalDateKey(new Date());
    var nowHHMM = getCurrentLocalHHMM();
    var schedules = getPatientReminderSchedules();
    var didTrigger = false;

    for (var i = 0; i < schedules.length; i++) {
      var s = schedules[i];
      if (!s.active) continue;
      if (s.lastTakenDate === todayKey) continue;
      if (s.timeHHMM === nowHHMM && s.lastTriggeredDate !== todayKey) {
        s.lastTriggeredDate = todayKey;
        triggerMedicationReminderAlert(s, false);
        didTrigger = true;
      }
    }

    if (didTrigger) {
      autoSaveDatabase();
    }
  }

  function startMedicationReminderTicker() {
    stopMedicationReminderTicker();
    if (!isPatientRole(currentUser)) {
      renderMedicationReminderAlerts();
      return;
    }
    checkScheduledMedicationReminders();
    medicationReminderTimerId = window.setInterval(checkScheduledMedicationReminders, 10000);
  }

  function stopMedicationReminderTicker() {
    if (medicationReminderTimerId !== null) {
      window.clearInterval(medicationReminderTimerId);
      medicationReminderTimerId = null;
    }
  }

  function handleToggleMedicationReminders(enabled) {
    if (!isPatientRole(currentUser)) return;
    var pref = getPatientReminderPref();
    pref.enabled = Boolean(enabled);

    if (pref.enabled && typeof window !== "undefined" && "Notification" in window && window.Notification.permission === "default") {
      try {
        var permResult = window.Notification.requestPermission(function () {
          if (activeSection === "patient-health") {
            renderMedicationReminders();
          }
        });
        if (permResult && typeof permResult.then === "function") {
          permResult.then(function () {
            if (activeSection === "patient-health") {
              renderMedicationReminders();
            }
          });
        }
      } catch (e) {
        /* fallback gracefully to local badge alerts */
      }
    }

    if (!pref.enabled) {
      activeDueReminders = [];
      renderMedicationReminderAlerts();
    }

    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      pref.enabled ? "Medication Reminders Enabled" : "Medication Reminders Disabled",
      pref.enabled
        ? "Enabled medication reminders for scheduled dose alerts."
        : "Turned off medication reminders.",
      "INFO"
    );
    autoSaveDatabase();
    renderMedicationReminders();

    if (pref.enabled) {
      checkScheduledMedicationReminders();
      showToast("Medication reminders enabled.", "success");
    } else {
      showToast("Medication reminders turned off.", "info");
    }
  }

  function handleAddMedicationReminderSubmit(e) {
    e.preventDefault();
    if (!isPatientRole(currentUser)) return;
    ensureMedicationRemindersSchema();

    var name = document.getElementById("rem-med-name").value.trim();
    var dosage = document.getElementById("rem-med-dosage").value.trim();
    var timeVal = document.getElementById("rem-med-time").value;

    if (!name || !timeVal) {
      showToast("Medication Name and Scheduled Time are required.", "error");
      return;
    }

    var newSchedule = {
      id: "rem-" + Date.now(),
      patientUsername: currentUser.username,
      medicationName: name,
      dosage: dosage,
      timeHHMM: timeVal,
      active: true,
      lastTriggeredDate: null,
      lastTakenDate: null
    };

    db.medicationReminders.schedules.unshift(newSchedule);
    document.getElementById("med-reminder-form").reset();
    autoSaveDatabase();
    renderMedicationReminders();
    checkScheduledMedicationReminders();
    showToast("Added reminder for " + name + " at " + formatTimeHHMM(timeVal) + ".", "success");
  }

  function handleImportRxToReminders() {
    if (!isPatientRole(currentUser)) return;
    ensureMedicationRemindersSchema();
    var analytics = computePatientHealthAnalytics();
    var existing = getPatientReminderSchedules();
    var existingNames = {};
    for (var i = 0; i < existing.length; i++) {
      existingNames[existing[i].medicationName.toLowerCase()] = true;
    }

    var addedCount = 0;
    var defaultSlots = ["09:00", "14:00", "21:00"];
    for (var m = 0; m < analytics.medFrequencyList.length; m++) {
      var medName = analytics.medFrequencyList[m].name;
      if (!existingNames[medName.toLowerCase()]) {
        db.medicationReminders.schedules.push({
          id: "rem-" + Date.now() + "-" + m,
          patientUsername: currentUser.username,
          medicationName: medName,
          dosage: "From doctor E-Prescription",
          timeHHMM: defaultSlots[addedCount % defaultSlots.length],
          active: true,
          lastTriggeredDate: null,
          lastTakenDate: null
        });
        existingNames[medName.toLowerCase()] = true;
        addedCount++;
      }
    }

    if (addedCount === 0) {
      showToast("All medications from your E-Prescriptions already have scheduled reminders.", "info");
      return;
    }

    autoSaveDatabase();
    renderMedicationReminders();
    checkScheduledMedicationReminders();
    showToast("Imported " + addedCount + " medication schedule(s) from your E-Prescriptions.", "success");
  }

  function triggerTestMedicationAlert() {
    if (!isPatientRole(currentUser)) return;
    var pref = getPatientReminderPref();
    if (!pref.enabled) {
      handleToggleMedicationReminders(true);
    }
    var schedules = getPatientReminderSchedules();
    var target = null;
    for (var i = 0; i < schedules.length; i++) {
      if (schedules[i].active) {
        target = schedules[i];
        break;
      }
    }
    if (!target) {
      target = {
        id: "rem-sample",
        medicationName: "Tab Panadol 500mg",
        dosage: "1 tab after meal",
        timeHHMM: getCurrentLocalHHMM()
      };
    }
    triggerMedicationReminderAlert(target, true);
  }

  function markReminderTaken(remId) {
    ensureMedicationRemindersSchema();
    var todayKey = toLocalDateKey(new Date());
    var sched = findById(db.medicationReminders.schedules, remId);
    if (sched) {
      sched.lastTakenDate = todayKey;
      sched.lastTriggeredDate = todayKey;
    }
    activeDueReminders = activeDueReminders.filter(function (a) {
      return a.id !== remId;
    });
    autoSaveDatabase();
    renderMedicationReminderAlerts();
    if (activeSection === "patient-health") {
      renderMedicationReminders();
    }
    showToast(
      sched ? "Marked " + sched.medicationName + " as taken for today." : "Medication dose marked taken.",
      "success"
    );
  }

  function toggleReminderPause(remId) {
    ensureMedicationRemindersSchema();
    var sched = findById(db.medicationReminders.schedules, remId);
    if (!sched || sched.patientUsername !== currentUser.username) return;
    sched.active = !sched.active;
    if (!sched.active) {
      activeDueReminders = activeDueReminders.filter(function (a) {
        return a.id !== remId;
      });
    }
    autoSaveDatabase();
    renderMedicationReminderAlerts();
    renderMedicationReminders();
    showToast(sched.active ? "Resumed reminder for " + sched.medicationName + "." : "Paused reminder for " + sched.medicationName + ".", "info");
  }

  function deleteMedicationReminder(remId) {
    ensureMedicationRemindersSchema();
    var idx = -1;
    for (var i = 0; i < db.medicationReminders.schedules.length; i++) {
      if (
        db.medicationReminders.schedules[i].id === remId &&
        db.medicationReminders.schedules[i].patientUsername === currentUser.username
      ) {
        idx = i;
        break;
      }
    }
    if (idx === -1) return;
    var removed = db.medicationReminders.schedules.splice(idx, 1)[0];
    activeDueReminders = activeDueReminders.filter(function (a) {
      return a.id !== remId;
    });
    autoSaveDatabase();
    renderMedicationReminderAlerts();
    renderMedicationReminders();
    showToast("Removed reminder for " + removed.medicationName + ".", "warning");
  }

  function dismissDueReminderAlert() {
    activeDueReminders = [];
    renderMedicationReminderAlerts();
    if (activeSection === "patient-health") {
      renderMedicationReminders();
    }
  }

  function renderMedicationReminderAlerts() {
    var quickWrap = document.getElementById("quick-med-reminder-toggle-wrap");
    var quickToggle = document.getElementById("toggle-med-reminders-quick");
    var badgeBtn = document.getElementById("med-reminder-badge-btn");
    var badgeText = document.getElementById("med-reminder-badge-text");
    var bannerEl = document.getElementById("med-reminder-alert-banner");
    var bannerTitle = document.getElementById("med-reminder-alert-title");
    var bannerDetails = document.getElementById("med-reminder-alert-details");

    if (quickWrap && quickToggle) {
      if (isPatientRole(currentUser)) {
        var pref = getPatientReminderPref();
        quickWrap.classList.remove("hidden");
        quickToggle.checked = Boolean(pref.enabled);
        quickToggle.setAttribute("aria-checked", pref.enabled ? "true" : "false");
      } else {
        quickWrap.classList.add("hidden");
      }
    }

    if (!badgeBtn || !bannerEl) return;

    if (!isPatientRole(currentUser) || activeDueReminders.length === 0) {
      badgeBtn.classList.add("hidden");
      bannerEl.classList.add("hidden");
      return;
    }

    var primary = activeDueReminders[0];
    var count = activeDueReminders.length;

    badgeText.textContent =
      count === 1
        ? "Medication Due: " + primary.medicationName
        : count + " Medications Due";
    badgeBtn.classList.remove("hidden");

    bannerTitle.textContent =
      count === 1
        ? "Medication Reminder Due (" + formatTimeHHMM(primary.timeHHMM) + ")"
        : count + " Medication Reminders Due";

    bannerDetails.textContent =
      primary.medicationName +
      (primary.dosage ? " · " + primary.dosage : "") +
      (count > 1 ? " (+ " + (count - 1) + " more scheduled)" : "");

    bannerEl.setAttribute("data-primary-rem-id", primary.id);
    bannerEl.classList.remove("hidden");
  }

  function renderMedicationReminders() {
    if (!isPatientRole(currentUser)) return;
    var pref = getPatientReminderPref();
    var toggleEl = document.getElementById("toggle-med-reminders");
    var quickToggle = document.getElementById("toggle-med-reminders-quick");
    var toggleLabel = document.getElementById("med-reminders-toggle-label");
    var permText = document.getElementById("med-reminder-permission-text");

    if (toggleEl) {
      toggleEl.checked = Boolean(pref.enabled);
      toggleEl.setAttribute("aria-checked", pref.enabled ? "true" : "false");
    }
    if (quickToggle) {
      quickToggle.checked = Boolean(pref.enabled);
      quickToggle.setAttribute("aria-checked", pref.enabled ? "true" : "false");
    }
    if (toggleLabel) {
      toggleLabel.textContent = pref.enabled ? "Reminders On" : "Reminders Off";
    }
    if (permText) {
      permText.textContent = getNotificationPermissionDescription(pref.enabled);
    }

    var listEl = document.getElementById("med-reminders-list");
    if (!listEl) return;
    var schedules = getPatientReminderSchedules();

    if (schedules.length === 0) {
      listEl.innerHTML =
        '<div class="empty-state">No medication reminder times scheduled yet. Add a medication above or click "Import from E-Rx".</div>';
      return;
    }

    var todayKey = toLocalDateKey(new Date());
    var dueMap = {};
    for (var d = 0; d < activeDueReminders.length; d++) {
      dueMap[activeDueReminders[d].id] = true;
    }

    listEl.innerHTML = schedules
      .map(function (s) {
        var isDue = Boolean(dueMap[s.id]);
        var isTakenToday = s.lastTakenDate === todayKey;
        var stateLabel = !s.active
          ? "Paused"
          : isDue
          ? "Due now"
          : isTakenToday
          ? "Taken today"
          : pref.enabled
          ? "Scheduled daily"
          : "Alerts off";

        return (
          '<article class="med-reminder-row' +
          (isDue ? " is-due" : "") +
          (!s.active ? " is-paused" : "") +
          '">' +
          '<div class="med-reminder-info">' +
          '<div class="med-reminder-title">' +
          escapeHtml(s.medicationName) +
          ' · <span class="mono tabular-nums">' +
          escapeHtml(formatTimeHHMM(s.timeHHMM)) +
          "</span></div>" +
          '<div class="med-reminder-meta">' +
          (s.dosage ? escapeHtml(s.dosage) + " · " : "") +
          "<span>" +
          escapeHtml(stateLabel) +
          "</span></div>" +
          "</div>" +
          '<div class="med-reminder-actions">' +
          (s.active && !isTakenToday
            ? '<button type="button" class="btn btn-primary btn-sm" data-mark-rem-taken="' +
              escapeHtml(s.id) +
              '">Mark Taken</button>'
            : "") +
          '<button type="button" class="btn btn-outline btn-sm" data-toggle-rem-pause="' +
          escapeHtml(s.id) +
          '">' +
          (s.active ? "Pause" : "Resume") +
          "</button>" +
          '<button type="button" class="btn btn-danger-outline btn-sm" data-delete-rem="' +
          escapeHtml(s.id) +
          '">Remove</button>' +
          "</div>" +
          "</article>"
        );
      })
      .join("");
  }

  /* =========================================================
     12F. BODY MASS INDEX (BMI) TRACKER & SECONDARY LINE CHART
     ========================================================= */
  function calculateBmi(heightCm, weightKg) {
    if (!heightCm || !weightKg || heightCm <= 0 || weightKg <= 0) return null;
    var heightMeters = heightCm / 100;
    var raw = weightKg / (heightMeters * heightMeters);
    return Math.round(raw * 10) / 10;
  }

  function getBmiCategoryInfo(bmi) {
    if (bmi === null || isNaN(bmi)) {
      return { label: "—", statusClass: "" };
    }
    if (bmi < 18.5) {
      return { label: "Underweight", statusClass: "status-warning" };
    }
    if (bmi < 25.0) {
      return { label: "Normal weight", statusClass: "status-success" };
    }
    if (bmi < 30.0) {
      return { label: "Overweight", statusClass: "status-warning" };
    }
    return { label: "Obese", statusClass: "status-danger" };
  }

  function getPatientBmiRecords() {
    ensureBmiRecordsSchema();
    if (!currentUser) return [];
    return db.bmiRecords
      .filter(function (rec) {
        return rec.patientUsername === currentUser.username;
      })
      .slice()
      .sort(function (a, b) {
        var dateCmp = String(a.date).localeCompare(String(b.date));
        if (dateCmp !== 0) return dateCmp;
        return String(a.createdAt || "").localeCompare(String(b.createdAt || ""));
      });
  }

  function updateBmiLivePreview() {
    var previewEl = document.getElementById("bmi-live-preview");
    var heightInput = document.getElementById("bmi-height-cm");
    var weightInput = document.getElementById("bmi-weight-kg");
    if (!previewEl || !heightInput || !weightInput) return;

    var heightCm = parseFloat(heightInput.value);
    var weightKg = parseFloat(weightInput.value);
    if (isNaN(heightCm) || isNaN(weightKg) || heightCm < 50 || heightCm > 260 || weightKg < 10 || weightKg > 400) {
      previewEl.textContent = "Enter height & weight";
      previewEl.className = "bmi-live-preview tabular-nums";
      return;
    }

    var bmi = calculateBmi(heightCm, weightKg);
    var cat = getBmiCategoryInfo(bmi);
    previewEl.textContent = bmi.toFixed(1) + " kg/m² · " + cat.label;
    previewEl.className = "bmi-live-preview tabular-nums " + cat.statusClass;
  }

  function handleBmiFormSubmit(e) {
    e.preventDefault();
    if (!isPatientRole(currentUser)) return;
    ensureBmiRecordsSchema();

    var heightInput = document.getElementById("bmi-height-cm");
    var weightInput = document.getElementById("bmi-weight-kg");
    var dateInput = document.getElementById("bmi-date");

    var heightCm = Math.round(parseFloat(heightInput.value) * 10) / 10;
    var weightKg = Math.round(parseFloat(weightInput.value) * 10) / 10;
    var dateVal = dateInput.value;

    if (isNaN(heightCm) || heightCm < 50 || heightCm > 260) {
      showToast("Please enter a valid height between 50 cm and 260 cm.", "error");
      return;
    }
    if (isNaN(weightKg) || weightKg < 10 || weightKg > 400) {
      showToast("Please enter a valid weight between 10 kg and 400 kg.", "error");
      return;
    }
    if (!dateVal) {
      showToast("Please select a measurement date.", "error");
      return;
    }

    var bmiVal = calculateBmi(heightCm, weightKg);
    var cat = getBmiCategoryInfo(bmiVal);

    db.bmiRecords.push({
      id: "bmi-" + Date.now(),
      patientUsername: currentUser.username,
      date: dateVal,
      heightCm: heightCm,
      weightKg: weightKg,
      bmi: bmiVal,
      createdAt: new Date().toISOString()
    });

    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "BMI Measurement Recorded",
      "Logged " + weightKg + " kg / " + heightCm + " cm (BMI " + bmiVal.toFixed(1) + ", " + cat.label + ") on " + dateVal + ".",
      "INFO"
    );
    autoSaveDatabase();
    weightInput.value = "";
    updateBmiLivePreview();
    renderPatientBmiTracker();
    showToast("BMI recorded: " + bmiVal.toFixed(1) + " (" + cat.label + ").", "success");
  }

  function deleteBmiRecord(bmiId) {
    ensureBmiRecordsSchema();
    var idx = -1;
    for (var i = 0; i < db.bmiRecords.length; i++) {
      if (db.bmiRecords[i].id === bmiId && db.bmiRecords[i].patientUsername === currentUser.username) {
        idx = i;
        break;
      }
    }
    if (idx === -1) return;
    var removed = db.bmiRecords.splice(idx, 1)[0];
    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "BMI Measurement Removed",
      "Removed BMI log from " + removed.date + " (" + removed.bmi.toFixed(1) + ").",
      "WARNING"
    );
    autoSaveDatabase();
    renderPatientBmiTracker();
    showToast("Removed BMI measurement from " + removed.date + ".", "warning");
  }

  function drawPatientBmiCanvas(records) {
    var canvas = document.getElementById("patient-bmi-canvas");
    if (!canvas || !canvas.parentElement) return;

    var dpr = window.devicePixelRatio || 1;
    var rect = canvas.parentElement.getBoundingClientRect();
    var width = Math.max(320, rect.width);
    var height = Math.max(210, rect.height);

    canvas.width = width * dpr;
    canvas.height = height * dpr;
    canvas.style.width = width + "px";
    canvas.style.height = height + "px";

    var ctx = canvas.getContext("2d");
    ctx.scale(dpr, dpr);
    ctx.clearRect(0, 0, width, height);

    if (!records || records.length === 0) {
      ctx.fillStyle = "#64748b";
      ctx.font = '500 14px "Segoe UI", system-ui, sans-serif';
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText("Record your first height and weight measurement above to plot your BMI trend line.", width / 2, height / 2);
      return;
    }

    var padLeft = 48;
    var padRight = 28;
    var padTop = 24;
    var padBottom = 38;
    var chartW = width - padLeft - padRight;
    var chartH = height - padTop - padBottom;

    var minBmi = 15;
    var maxBmi = 34;
    for (var m = 0; m < records.length; m++) {
      if (records[m].bmi - 2 < minBmi) minBmi = Math.floor(records[m].bmi - 2);
      if (records[m].bmi + 2 > maxBmi) maxBmi = Math.ceil(records[m].bmi + 2);
    }
    var range = Math.max(10, maxBmi - minBmi);

    function yForBmi(val) {
      return padTop + chartH - ((val - minBmi) / range) * chartH;
    }

    // Draw healthy BMI reference band (18.5 - 24.9)
    var bandTopY = Math.max(padTop, yForBmi(24.9));
    var bandBottomY = Math.min(padTop + chartH, yForBmi(18.5));
    if (bandBottomY > bandTopY) {
      ctx.fillStyle = "rgba(22, 163, 74, 0.11)";
      ctx.fillRect(padLeft, bandTopY, chartW, bandBottomY - bandTopY);

      ctx.strokeStyle = "rgba(22, 163, 74, 0.35)";
      ctx.lineWidth = 1;
      ctx.setLineDash([4, 4]);
      ctx.beginPath();
      ctx.moveTo(padLeft, bandTopY);
      ctx.lineTo(padLeft + chartW, bandTopY);
      ctx.moveTo(padLeft, bandBottomY);
      ctx.lineTo(padLeft + chartW, bandBottomY);
      ctx.stroke();
      ctx.setLineDash([]);

      ctx.fillStyle = "#15803d";
      ctx.font = '600 10.5px "Segoe UI", system-ui, sans-serif';
      ctx.textAlign = "right";
      ctx.textBaseline = "top";
      ctx.fillText("Healthy (18.5–24.9)", padLeft + chartW - 6, bandTopY + 4);
    }

    // Horizontal grid lines & Y-axis ticks
    var gridSteps = 4;
    ctx.font = '500 11px "IBM Plex Mono", Consolas, monospace';
    for (var s = 0; s <= gridSteps; s++) {
      var val = minBmi + (range / gridSteps) * s;
      var gy = yForBmi(val);
      ctx.strokeStyle = "#e2e8f0";
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(padLeft, gy);
      ctx.lineTo(padLeft + chartW, gy);
      ctx.stroke();

      ctx.fillStyle = "#64748b";
      ctx.textAlign = "right";
      ctx.textBaseline = "middle";
      ctx.fillText(val.toFixed(1), padLeft - 8, gy);
    }

    // Compute coordinates
    var coords = [];
    for (var i = 0; i < records.length; i++) {
      var x =
        records.length === 1
          ? padLeft + chartW / 2
          : padLeft + (i / (records.length - 1)) * (chartW - 40) + 20;
      var y = yForBmi(records[i].bmi);
      coords.push({ x: x, y: y, rec: records[i] });
    }

    var accentColor = getBrandColor();
    var accentRgb = hexToRgb(accentColor);

    if (coords.length > 1) {
      ctx.fillStyle = "rgba(" + accentRgb.r + ", " + accentRgb.g + ", " + accentRgb.b + ", 0.10)";
      ctx.beginPath();
      ctx.moveTo(coords[0].x, padTop + chartH);
      for (var a = 0; a < coords.length; a++) {
        ctx.lineTo(coords[a].x, coords[a].y);
      }
      ctx.lineTo(coords[coords.length - 1].x, padTop + chartH);
      ctx.closePath();
      ctx.fill();

      ctx.strokeStyle = accentColor;
      ctx.lineWidth = 2.75;
      ctx.lineJoin = "round";
      ctx.beginPath();
      for (var l = 0; l < coords.length; l++) {
        if (l === 0) {
          ctx.moveTo(coords[l].x, coords[l].y);
        } else {
          ctx.lineTo(coords[l].x, coords[l].y);
        }
      }
      ctx.stroke();
    }

    // Data nodes, labels, and X-axis dates
    for (var n = 0; n < coords.length; n++) {
      var node = coords[n];
      ctx.fillStyle = "#ffffff";
      ctx.strokeStyle = accentColor;
      ctx.lineWidth = 2.5;
      ctx.beginPath();
      ctx.arc(node.x, node.y, 5, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();

      ctx.fillStyle = "#0f172a";
      ctx.font = '700 12px "IBM Plex Mono", Consolas, monospace';
      ctx.textAlign = "center";
      ctx.textBaseline = "bottom";
      ctx.fillText(node.rec.bmi.toFixed(1), node.x, node.y - 9);

      ctx.fillStyle = "#64748b";
      ctx.font = '500 10.5px "IBM Plex Mono", Consolas, monospace';
      ctx.textBaseline = "top";
      ctx.fillText(node.rec.weightKg + " kg", node.x, node.y + 8);

      ctx.fillStyle = "#475569";
      ctx.font = '600 11.5px "Segoe UI", system-ui, sans-serif';
      ctx.textBaseline = "top";
      ctx.fillText(String(node.rec.date).slice(5), node.x, padTop + chartH + 10);
    }
  }

  function renderPatientBmiTracker() {
    if (!isPatientRole(currentUser)) return;
    var records = getPatientBmiRecords();

    var dateInput = document.getElementById("bmi-date");
    if (dateInput && !dateInput.value) {
      dateInput.value = toLocalDateKey(new Date());
    }
    var heightInput = document.getElementById("bmi-height-cm");
    if (heightInput && !heightInput.value && records.length > 0) {
      heightInput.value = String(records[records.length - 1].heightCm);
    }
    updateBmiLivePreview();

    var latestValEl = document.getElementById("bmi-latest-value");
    var latestDateEl = document.getElementById("bmi-latest-date");
    var catValEl = document.getElementById("bmi-category-value");
    var hwMetaEl = document.getElementById("bmi-height-weight-meta");
    var deltaEl = document.getElementById("bmi-weight-delta");
    var countEl = document.getElementById("bmi-records-count");

    if (records.length === 0) {
      latestValEl.textContent = "—";
      latestDateEl.textContent = "No entries recorded";
      catValEl.textContent = "—";
      catValEl.className = "bmi-summary-value";
      hwMetaEl.textContent = "Height & weight pending";
      deltaEl.textContent = "—";
      countEl.textContent = "0 measurements logged";
    } else {
      var latest = records[records.length - 1];
      var cat = getBmiCategoryInfo(latest.bmi);
      latestValEl.textContent = latest.bmi.toFixed(1) + " kg/m²";
      latestDateEl.textContent = "Measured " + latest.date;
      catValEl.textContent = cat.label;
      catValEl.className = "bmi-summary-value " + cat.statusClass;
      hwMetaEl.textContent = latest.heightCm + " cm · " + latest.weightKg + " kg";

      if (records.length > 1) {
        var first = records[0];
        var weightDiff = Math.round((latest.weightKg - first.weightKg) * 10) / 10;
        var bmiDiff = Math.round((latest.bmi - first.bmi) * 10) / 10;
        deltaEl.textContent = (weightDiff > 0 ? "+" : "") + weightDiff.toFixed(1) + " kg";
        countEl.textContent =
          (bmiDiff > 0 ? "+" : "") +
          bmiDiff.toFixed(1) +
          " BMI since " +
          first.date +
          " (" +
          records.length +
          " logs)";
      } else {
        deltaEl.textContent = "Baseline";
        countEl.textContent = "1 measurement logged";
      }
    }

    drawPatientBmiCanvas(records);

    var historyEl = document.getElementById("patient-bmi-history");
    if (!historyEl) return;

    if (records.length === 0) {
      historyEl.innerHTML =
        '<div class="empty-state">No BMI measurements recorded yet. Enter your height and weight above to begin tracking your BMI trend.</div>';
      return;
    }

    var rowsHtml = records
      .slice()
      .reverse()
      .map(function (rec) {
        var catInfo = getBmiCategoryInfo(rec.bmi);
        return (
          "<tr>" +
          '<td class="mono tabular-nums">' +
          escapeHtml(rec.date) +
          "</td>" +
          '<td class="tabular-nums">' +
          rec.heightCm +
          " cm</td>" +
          '<td class="tabular-nums">' +
          rec.weightKg +
          " kg</td>" +
          '<td class="mono tabular-nums"><strong>' +
          rec.bmi.toFixed(1) +
          "</strong></td>" +
          '<td><span class="status-label ' +
          catInfo.statusClass +
          '">' +
          escapeHtml(catInfo.label) +
          "</span></td>" +
          '<td class="text-right">' +
          '<button type="button" class="btn btn-danger-outline btn-sm" data-delete-bmi="' +
          escapeHtml(rec.id) +
          '">Remove</button>' +
          "</td>" +
          "</tr>"
        );
      })
      .join("");

    historyEl.innerHTML =
      '<div class="table-scroll">' +
      '<table class="data-table">' +
      "<thead><tr><th>Date</th><th>Height</th><th>Weight</th><th>BMI</th><th>Category</th><th class=\"text-right\">Action</th></tr></thead>" +
      "<tbody>" +
      rowsHtml +
      "</tbody></table></div>";
  }

  /* =========================================================
     12G. PATIENT VITALS LOGGER (BLOOD PRESSURE & HEART RATE)
     ========================================================= */
  function classifyBloodPressure(systolic, diastolic) {
    if (isNaN(systolic) || isNaN(diastolic)) {
      return { label: "—", statusClass: "" };
    }
    if (systolic < 90 || diastolic < 60) {
      return { label: "Low (Hypotensive)", statusClass: "status-warning" };
    }
    if (systolic >= 140 || diastolic >= 90) {
      return { label: "High (Stage 2)", statusClass: "status-danger" };
    }
    if (systolic >= 130 || diastolic >= 80) {
      return { label: "High (Stage 1)", statusClass: "status-warning" };
    }
    if (systolic >= 120 && diastolic < 80) {
      return { label: "Elevated", statusClass: "status-warning" };
    }
    return { label: "Normal", statusClass: "status-success" };
  }

  function classifyHeartRate(bpm) {
    if (isNaN(bpm)) {
      return { label: "—", statusClass: "" };
    }
    if (bpm < 60) {
      return { label: "Low (<60 BPM)", statusClass: "status-warning" };
    }
    if (bpm > 100) {
      return { label: "Elevated (>100 BPM)", statusClass: "status-warning" };
    }
    return { label: "Normal Resting", statusClass: "status-success" };
  }

  function getPatientVitalsRecords() {
    ensureVitalsRecordsSchema();
    if (!currentUser) return [];
    return db.vitalsRecords
      .filter(function (rec) {
        return rec.patientUsername === currentUser.username;
      })
      .slice()
      .sort(function (a, b) {
        var dateCmp = String(a.date).localeCompare(String(b.date));
        if (dateCmp !== 0) return dateCmp;
        var timeCmp = String(a.time || "00:00").localeCompare(String(b.time || "00:00"));
        if (timeCmp !== 0) return timeCmp;
        return String(a.createdAt || "").localeCompare(String(b.createdAt || ""));
      });
  }

  function updateVitalsLivePreview() {
    var previewEl = document.getElementById("vitals-live-preview");
    var sysInput = document.getElementById("vitals-systolic");
    var diaInput = document.getElementById("vitals-diastolic");
    var hrInput = document.getElementById("vitals-heart-rate");
    if (!previewEl || !sysInput || !diaInput || !hrInput) return;

    var sys = parseInt(sysInput.value, 10);
    var dia = parseInt(diaInput.value, 10);
    var hr = parseInt(hrInput.value, 10);

    if (
      isNaN(sys) ||
      isNaN(dia) ||
      isNaN(hr) ||
      sys < 60 ||
      sys > 260 ||
      dia < 30 ||
      dia > 160 ||
      hr < 30 ||
      hr > 220 ||
      sys <= dia
    ) {
      previewEl.textContent = sys <= dia && !isNaN(sys) && !isNaN(dia) ? "Systolic must exceed Diastolic" : "Enter BP & BPM";
      previewEl.className = "bmi-live-preview tabular-nums";
      return;
    }

    var bpCat = classifyBloodPressure(sys, dia);
    previewEl.textContent = sys + "/" + dia + " mmHg · " + hr + " BPM · " + bpCat.label;
    previewEl.className = "bmi-live-preview tabular-nums " + bpCat.statusClass;
  }

  function handleVitalsFormSubmit(e) {
    e.preventDefault();
    if (!isPatientRole(currentUser)) return;
    ensureVitalsRecordsSchema();

    var sysInput = document.getElementById("vitals-systolic");
    var diaInput = document.getElementById("vitals-diastolic");
    var hrInput = document.getElementById("vitals-heart-rate");
    var dateInput = document.getElementById("vitals-date");
    var timeInput = document.getElementById("vitals-time");
    var noteInput = document.getElementById("vitals-note");

    var systolic = parseInt(sysInput.value, 10);
    var diastolic = parseInt(diaInput.value, 10);
    var heartRate = parseInt(hrInput.value, 10);
    var dateVal = dateInput.value;
    var timeVal = timeInput.value || getCurrentLocalHHMM();
    var noteVal = noteInput.value.trim();

    if (isNaN(systolic) || systolic < 60 || systolic > 260) {
      showToast("Please enter a valid Systolic BP between 60 and 260 mmHg.", "error");
      return;
    }
    if (isNaN(diastolic) || diastolic < 30 || diastolic > 160) {
      showToast("Please enter a valid Diastolic BP between 30 and 160 mmHg.", "error");
      return;
    }
    if (systolic <= diastolic) {
      showToast("Systolic pressure must be higher than Diastolic pressure.", "error");
      return;
    }
    if (isNaN(heartRate) || heartRate < 30 || heartRate > 220) {
      showToast("Please enter a valid Heart Rate between 30 and 220 BPM.", "error");
      return;
    }
    if (!dateVal) {
      showToast("Please select a reading date.", "error");
      return;
    }

    var bpCat = classifyBloodPressure(systolic, diastolic);

    db.vitalsRecords.push({
      id: "vital-" + Date.now(),
      patientUsername: currentUser.username,
      date: dateVal,
      time: timeVal,
      systolic: systolic,
      diastolic: diastolic,
      heartRate: heartRate,
      note: noteVal,
      createdAt: new Date().toISOString()
    });

    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "Patient Vitals Logged",
      "Recorded BP " +
        systolic +
        "/" +
        diastolic +
        " mmHg (" +
        bpCat.label +
        ") and Pulse " +
        heartRate +
        " BPM on " +
        dateVal +
        ".",
      "INFO"
    );
    autoSaveDatabase();
    sysInput.value = "";
    diaInput.value = "";
    hrInput.value = "";
    noteInput.value = "";
    updateVitalsLivePreview();
    renderPatientVitalsLogger();
    showToast("Vitals logged: " + systolic + "/" + diastolic + " mmHg, " + heartRate + " BPM.", "success");
  }

  function deleteVitalRecord(vitalId) {
    ensureVitalsRecordsSchema();
    var idx = -1;
    for (var i = 0; i < db.vitalsRecords.length; i++) {
      if (db.vitalsRecords[i].id === vitalId && db.vitalsRecords[i].patientUsername === currentUser.username) {
        idx = i;
        break;
      }
    }
    if (idx === -1) return;
    var removed = db.vitalsRecords.splice(idx, 1)[0];
    addAuditLog(
      currentUser.fullName,
      currentUser.role,
      "Vital Reading Removed",
      "Removed vitals reading from " + removed.date + " (" + removed.systolic + "/" + removed.diastolic + " mmHg).",
      "WARNING"
    );
    autoSaveDatabase();
    renderPatientVitalsLogger();
    showToast("Removed vitals reading from " + removed.date + ".", "warning");
  }

  function drawPatientVitalsCanvas(records) {
    var canvas = document.getElementById("patient-vitals-canvas");
    if (!canvas || !canvas.parentElement) return;

    var dpr = window.devicePixelRatio || 1;
    var rect = canvas.parentElement.getBoundingClientRect();
    var width = Math.max(320, rect.width);
    var height = Math.max(210, rect.height);

    canvas.width = width * dpr;
    canvas.height = height * dpr;
    canvas.style.width = width + "px";
    canvas.style.height = height + "px";

    var ctx = canvas.getContext("2d");
    ctx.scale(dpr, dpr);
    ctx.clearRect(0, 0, width, height);

    if (!records || records.length === 0) {
      ctx.fillStyle = "#64748b";
      ctx.font = '500 14px "Segoe UI", system-ui, sans-serif';
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText(
        "Log your first Blood Pressure and Heart Rate reading above to plot your cardiovascular trend lines.",
        width / 2,
        height / 2
      );
      return;
    }

    var padLeft = 48;
    var padRight = 28;
    var padTop = 26;
    var padBottom = 38;
    var chartW = width - padLeft - padRight;
    var chartH = height - padTop - padBottom;

    var minVal = 50;
    var maxVal = 150;
    for (var m = 0; m < records.length; m++) {
      var low = Math.min(records[m].diastolic, records[m].heartRate);
      var high = Math.max(records[m].systolic, records[m].heartRate);
      if (low - 10 < minVal) minVal = Math.max(20, Math.floor((low - 10) / 10) * 10);
      if (high + 12 > maxVal) maxVal = Math.ceil((high + 12) / 10) * 10;
    }
    var range = Math.max(40, maxVal - minVal);

    function yForVal(val) {
      return padTop + chartH - ((val - minVal) / range) * chartH;
    }

    // Subtle 120 mmHg reference line
    if (120 > minVal && 120 < maxVal) {
      var refY = yForVal(120);
      ctx.strokeStyle = "rgba(220, 38, 38, 0.25)";
      ctx.lineWidth = 1;
      ctx.setLineDash([4, 4]);
      ctx.beginPath();
      ctx.moveTo(padLeft, refY);
      ctx.lineTo(padLeft + chartW, refY);
      ctx.stroke();
      ctx.setLineDash([]);

      ctx.fillStyle = "#b91c1c";
      ctx.font = '600 10px "Segoe UI", system-ui, sans-serif';
      ctx.textAlign = "right";
      ctx.textBaseline = "bottom";
      ctx.fillText("120 mmHg Target", padLeft + chartW - 4, refY - 2);
    }

    // Horizontal grid lines & Y-axis ticks
    var gridSteps = 5;
    ctx.font = '500 11px "IBM Plex Mono", Consolas, monospace';
    for (var s = 0; s <= gridSteps; s++) {
      var tickVal = minVal + (range / gridSteps) * s;
      var gy = yForVal(tickVal);
      ctx.strokeStyle = "#e2e8f0";
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(padLeft, gy);
      ctx.lineTo(padLeft + chartW, gy);
      ctx.stroke();

      ctx.fillStyle = "#64748b";
      ctx.textAlign = "right";
      ctx.textBaseline = "middle";
      ctx.fillText(String(Math.round(tickVal)), padLeft - 8, gy);
    }

    var coords = [];
    for (var i = 0; i < records.length; i++) {
      var x =
        records.length === 1
          ? padLeft + chartW / 2
          : padLeft + (i / (records.length - 1)) * (chartW - 44) + 22;
      coords.push({
        x: x,
        ySys: yForVal(records[i].systolic),
        yDia: yForVal(records[i].diastolic),
        yHr: yForVal(records[i].heartRate),
        rec: records[i]
      });
    }

    function drawSeriesLine(yKey, color, dashed) {
      if (coords.length < 2) return;
      ctx.save();
      ctx.strokeStyle = color;
      ctx.lineWidth = dashed ? 2.25 : 2.6;
      ctx.lineJoin = "round";
      if (dashed) ctx.setLineDash([5, 4]);
      ctx.beginPath();
      for (var k = 0; k < coords.length; k++) {
        if (k === 0) {
          ctx.moveTo(coords[k].x, coords[k][yKey]);
        } else {
          ctx.lineTo(coords[k].x, coords[k][yKey]);
        }
      }
      ctx.stroke();
      ctx.restore();
    }

    // Draw Systolic, Diastolic, and Heart Rate lines
    drawSeriesLine("ySys", "#dc2626", false);
    drawSeriesLine("yDia", "#0284c7", false);
    drawSeriesLine("yHr", "#16a34a", true);

    // Draw nodes, data labels, and X-axis dates
    for (var n = 0; n < coords.length; n++) {
      var pt = coords[n];

      // Systolic node & label
      ctx.fillStyle = "#ffffff";
      ctx.strokeStyle = "#dc2626";
      ctx.lineWidth = 2.4;
      ctx.beginPath();
      ctx.arc(pt.x, pt.ySys, 4.5, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();

      ctx.fillStyle = "#991b1b";
      ctx.font = '700 11px "IBM Plex Mono", Consolas, monospace';
      ctx.textAlign = "center";
      ctx.textBaseline = "bottom";
      ctx.fillText(String(pt.rec.systolic), pt.x, pt.ySys - 7);

      // Diastolic node & label
      ctx.fillStyle = "#ffffff";
      ctx.strokeStyle = "#0284c7";
      ctx.lineWidth = 2.4;
      ctx.beginPath();
      ctx.arc(pt.x, pt.yDia, 4.5, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();

      ctx.fillStyle = "#0369a1";
      ctx.font = '700 11px "IBM Plex Mono", Consolas, monospace';
      ctx.textAlign = "center";
      ctx.textBaseline = "top";
      ctx.fillText(String(pt.rec.diastolic), pt.x, pt.yDia + 7);

      // Heart Rate square/diamond marker & label
      ctx.fillStyle = "#16a34a";
      ctx.strokeStyle = "#ffffff";
      ctx.lineWidth = 1.5;
      ctx.beginPath();
      ctx.rect(pt.x - 4, pt.yHr - 4, 8, 8);
      ctx.fill();
      ctx.stroke();

      ctx.fillStyle = "#15803d";
      ctx.font = '600 10.5px "IBM Plex Mono", Consolas, monospace';
      ctx.textAlign = "left";
      ctx.textBaseline = "middle";
      ctx.fillText(pt.rec.heartRate + "bpm", pt.x + 7, pt.yHr);

      // X-axis label
      ctx.fillStyle = "#475569";
      ctx.font = '600 11.5px "Segoe UI", system-ui, sans-serif';
      ctx.textAlign = "center";
      ctx.textBaseline = "top";
      ctx.fillText(String(pt.rec.date).slice(5), pt.x, padTop + chartH + 10);
    }
  }

  function renderPatientVitalsLogger() {
    if (!isPatientRole(currentUser)) return;
    var records = getPatientVitalsRecords();

    var dateInput = document.getElementById("vitals-date");
    if (dateInput && !dateInput.value) {
      dateInput.value = toLocalDateKey(new Date());
    }
    var timeInput = document.getElementById("vitals-time");
    if (timeInput && !timeInput.value) {
      timeInput.value = getCurrentLocalHHMM();
    }
    updateVitalsLivePreview();

    var bpEl = document.getElementById("vitals-latest-bp");
    var bpMetaEl = document.getElementById("vitals-latest-bp-meta");
    var hrEl = document.getElementById("vitals-latest-hr");
    var hrMetaEl = document.getElementById("vitals-latest-hr-meta");
    var avgEl = document.getElementById("vitals-avg-summary");
    var countEl = document.getElementById("vitals-records-count");

    if (records.length === 0) {
      bpEl.textContent = "—";
      bpMetaEl.textContent = "No readings logged";
      hrEl.textContent = "—";
      hrEl.className = "bmi-summary-value tabular-nums";
      hrMetaEl.textContent = "Pulse status pending";
      avgEl.textContent = "—";
      countEl.textContent = "0 readings logged";
    } else {
      var latest = records[records.length - 1];
      var bpCat = classifyBloodPressure(latest.systolic, latest.diastolic);
      var hrCat = classifyHeartRate(latest.heartRate);

      bpEl.textContent = latest.systolic + " / " + latest.diastolic + " mmHg";
      bpEl.className = "bmi-summary-value tabular-nums " + bpCat.statusClass;
      bpMetaEl.textContent = bpCat.label + " · " + latest.date;

      hrEl.textContent = latest.heartRate + " BPM";
      hrEl.className = "bmi-summary-value tabular-nums " + hrCat.statusClass;
      hrMetaEl.textContent = hrCat.label + (latest.time ? " · " + formatTimeHHMM(latest.time) : "");

      var sumSys = 0;
      var sumDia = 0;
      var sumHr = 0;
      for (var i = 0; i < records.length; i++) {
        sumSys += records[i].systolic;
        sumDia += records[i].diastolic;
        sumHr += records[i].heartRate;
      }
      var avgSys = Math.round(sumSys / records.length);
      var avgDia = Math.round(sumDia / records.length);
      var avgHr = Math.round(sumHr / records.length);
      avgEl.textContent = avgSys + "/" + avgDia + " · " + avgHr + " BPM";
      countEl.textContent = records.length + (records.length === 1 ? " reading logged" : " readings logged");
    }

    drawPatientVitalsCanvas(records);

    var historyEl = document.getElementById("patient-vitals-history");
    if (!historyEl) return;

    if (records.length === 0) {
      historyEl.innerHTML =
        '<div class="empty-state">No blood pressure or heart rate readings logged yet. Record your vitals above to start tracking trends.</div>';
      return;
    }

    var rowsHtml = records
      .slice()
      .reverse()
      .map(function (rec) {
        var bpStatus = classifyBloodPressure(rec.systolic, rec.diastolic);
        return (
          "<tr>" +
          '<td class="mono tabular-nums">' +
          escapeHtml(rec.date) +
          (rec.time ? '<br><span class="text-muted-sm">' + escapeHtml(formatTimeHHMM(rec.time)) + "</span>" : "") +
          "</td>" +
          '<td class="mono tabular-nums"><strong>' +
          rec.systolic +
          " / " +
          rec.diastolic +
          "</strong> mmHg</td>" +
          '<td class="mono tabular-nums">' +
          rec.heartRate +
          " BPM</td>" +
          '<td><span class="status-label ' +
          bpStatus.statusClass +
          '">' +
          escapeHtml(bpStatus.label) +
          "</span></td>" +
          "<td>" +
          escapeHtml(rec.note || "—") +
          "</td>" +
          '<td class="text-right">' +
          '<button type="button" class="btn btn-danger-outline btn-sm" data-delete-vital="' +
          escapeHtml(rec.id) +
          '">Remove</button>' +
          "</td>" +
          "</tr>"
        );
      })
      .join("");

    historyEl.innerHTML =
      '<div class="table-scroll">' +
      '<table class="data-table">' +
      '<thead><tr><th>Date &amp; Time</th><th>Blood Pressure</th><th>Heart Rate</th><th>BP Status</th><th>Context / Note</th><th class="text-right">Action</th></tr></thead>' +
      "<tbody>" +
      rowsHtml +
      "</tbody></table></div>";
  }

  /* =========================================================
     13. UTILITY & EVENT WIRING
     ========================================================= */
  function findById(arr, id) {
    for (var i = 0; i < arr.length; i++) {
      if (arr[i].id === id) return arr[i];
    }
    return null;
  }

  function bindEvents() {
    // Auth Tabs
    var authTabs = document.querySelectorAll("[data-auth-tab]");
    for (var i = 0; i < authTabs.length; i++) {
      authTabs[i].addEventListener("click", function () {
        var mode = this.getAttribute("data-auth-tab");
        for (var j = 0; j < authTabs.length; j++) {
          var isMatch = authTabs[j].getAttribute("data-auth-tab") === mode;
          authTabs[j].classList.toggle("is-active", isMatch);
          authTabs[j].setAttribute("aria-selected", isMatch ? "true" : "false");
        }
        document.getElementById("signin-form").classList.toggle("hidden", mode !== "signin");
        document.getElementById("register-form").classList.toggle("hidden", mode !== "register");
      });
    }

    document.getElementById("signin-form").addEventListener("submit", handleSignInSubmit);
    document.getElementById("register-form").addEventListener("submit", handleRegisterSubmit);

    var demoBtns = document.querySelectorAll("[data-demo-role]");
    for (var d = 0; d < demoBtns.length; d++) {
      demoBtns[d].addEventListener("click", function () {
        handleQuickDemoLogin(this.getAttribute("data-demo-role"));
      });
    }
    document.getElementById("btn-guest-login").addEventListener("click", function () {
      handleQuickDemoLogin("guest");
    });

    // DB Export / Import & Sign Out
    document.getElementById("btn-save-db").addEventListener("click", exportClinicDbFile);
    document.getElementById("btn-prompt-export-db").addEventListener("click", exportClinicDbFile);
    document.getElementById("btn-dismiss-export-reminder").addEventListener("click", function () {
      exportReminderDismissed = true;
      renderDbExportReminder();
    });
    document.getElementById("btn-load-db").addEventListener("click", triggerLoadClinicDb);
    document.getElementById("btn-auth-load-db").addEventListener("click", triggerLoadClinicDb);
    document.getElementById("clinicdb-file-input").addEventListener("change", handleClinicDbFileSelected);
    document.getElementById("btn-sign-out").addEventListener("click", handleSignOut);

    // Top Nav Delegation
    document.getElementById("portal-nav").addEventListener("click", function (e) {
      var btn = e.target.closest("[data-nav-section]");
      if (btn) {
        switchSection(btn.getAttribute("data-nav-section"));
      }
    });

    // Admin Ledger & Audit Filters
    document.getElementById("ledger-search").addEventListener("input", function () {
      filters.ledgerSearch = this.value;
      renderLedgerTable();
    });
    document.getElementById("ledger-filter-tabs").addEventListener("click", function (e) {
      var btn = e.target.closest("[data-ledger-filter]");
      if (!btn) return;
      filters.ledgerType = btn.getAttribute("data-ledger-filter");
      var sibs = this.querySelectorAll(".segmented-tab");
      for (var k = 0; k < sibs.length; k++) {
        sibs[k].classList.toggle("is-active", sibs[k] === btn);
      }
      renderLedgerTable();
    });

    document.getElementById("audit-search").addEventListener("input", function () {
      filters.auditSearch = this.value;
      renderAuditLogs();
    });
    document.getElementById("audit-severity-filter").addEventListener("change", function () {
      filters.auditCategory = this.value;
      renderAuditLogs();
    });

    // Doctors Directory
    document.getElementById("doctor-search").addEventListener("input", function () {
      filters.doctorSearch = this.value;
      renderDoctorsDirectory();
    });
    document.getElementById("doctor-specialty-filter").addEventListener("change", function () {
      filters.doctorSpecialty = this.value;
      renderDoctorsDirectory();
    });
    document.getElementById("btn-add-doctor").addEventListener("click", function () {
      openDoctorModal(null);
    });
    document.getElementById("doctor-form").addEventListener("submit", handleDoctorFormSubmit);
    document.getElementById("doctors-grid").addEventListener("click", function (e) {
      var editBtn = e.target.closest("[data-edit-doctor]");
      if (editBtn) {
        openDoctorModal(editBtn.getAttribute("data-edit-doctor"));
        return;
      }
      var delBtn = e.target.closest("[data-delete-doctor]");
      if (delBtn) {
        deleteDoctor(delBtn.getAttribute("data-delete-doctor"));
        return;
      }
      var bookBtn = e.target.closest("[data-book-doctor]");
      if (bookBtn) {
        var docId = bookBtn.getAttribute("data-book-doctor");
        var chosenDoc = findById(db.doctors, docId);
        switchSection("appointments");
        populateBookingForm(docId);
        var bookingPanel = document.getElementById("patient-booking-panel");
        if (bookingPanel && !bookingPanel.classList.contains("hidden")) {
          bookingPanel.scrollIntoView({ behavior: "smooth", block: "start" });
        }
        var reasonEl = document.getElementById("book-reason");
        if (reasonEl) {
          reasonEl.focus();
        }
        if (chosenDoc) {
          showToast("Quick Book opened for " + chosenDoc.name + " (" + chosenDoc.specialty + ").", "info");
        }
      }
    });

    // Appointments & E-Prescriptions
    document.getElementById("book-doctor").addEventListener("change", updateBookingFeePreview);
    document.getElementById("booking-form").addEventListener("submit", handleBookingSubmit);
    document.getElementById("appointment-search").addEventListener("input", function () {
      filters.apptSearch = this.value;
      renderAppointmentsSection();
    });
    document.getElementById("appointment-filter-tabs").addEventListener("click", function (e) {
      var btn = e.target.closest("[data-appt-filter]");
      if (!btn) return;
      filters.apptStatus = btn.getAttribute("data-appt-filter");
      var sibs = this.querySelectorAll(".segmented-tab");
      for (var k = 0; k < sibs.length; k++) {
        sibs[k].classList.toggle("is-active", sibs[k] === btn);
      }
      renderAppointmentsSection();
    });
    function handleAppointmentActionClick(e) {
      var rxBtn = e.target.closest("[data-write-rx]");
      if (rxBtn) {
        openPrescriptionModal(rxBtn.getAttribute("data-write-rx"));
        return;
      }
      var completeBtn = e.target.closest("[data-complete-appt]");
      if (completeBtn) {
        markAppointmentCompleted(completeBtn.getAttribute("data-complete-appt"));
        return;
      }
      var notifyBtn = e.target.closest("[data-notify-patient]");
      if (notifyBtn) {
        notifyPatientAppointmentCompleted(notifyBtn.getAttribute("data-notify-patient"), true);
        return;
      }
      var printRxBtn = e.target.closest("[data-print-rx]");
      if (printRxBtn) {
        openPrintablePrescription(printRxBtn.getAttribute("data-print-rx"));
        return;
      }
      var printInvBtn = e.target.closest("[data-print-appt-invoice]");
      if (printInvBtn) {
        openPrintableAppointmentInvoice(printInvBtn.getAttribute("data-print-appt-invoice"));
        return;
      }
      var waBtn = e.target.closest("[data-wa-reminder]");
      if (waBtn) {
        openWhatsAppReminderModal(waBtn.getAttribute("data-wa-reminder"));
      }
    }

    document.getElementById("appointments-list").addEventListener("click", handleAppointmentActionClick);
    document.getElementById("selected-day-appointments").addEventListener("click", handleAppointmentActionClick);

    document.querySelector(".calendar-nav-group").addEventListener("click", function (e) {
      var navBtn = e.target.closest("[data-cal-nav]");
      if (!navBtn) return;
      var dir = navBtn.getAttribute("data-cal-nav");
      if (dir === "prev") {
        var prevDt = new Date(calendarState.year, calendarState.month - 1, 1);
        calendarState.year = prevDt.getFullYear();
        calendarState.month = prevDt.getMonth();
      } else if (dir === "next") {
        var nextDt = new Date(calendarState.year, calendarState.month + 1, 1);
        calendarState.year = nextDt.getFullYear();
        calendarState.month = nextDt.getMonth();
      } else if (dir === "today") {
        var now = new Date();
        calendarState.year = now.getFullYear();
        calendarState.month = now.getMonth();
        calendarState.selectedDate = toLocalDateKey(now);
      }
      renderAppointmentsSection();
    });

    document.getElementById("appointments-calendar-grid").addEventListener("click", function (e) {
      var cell = e.target.closest("[data-cal-date]");
      if (!cell) return;
      var dateKey = cell.getAttribute("data-cal-date");
      var parsed = parseDateKey(dateKey);
      if (parsed) {
        calendarState.year = parsed.getFullYear();
        calendarState.month = parsed.getMonth();
        calendarState.selectedDate = dateKey;
        renderAppointmentsSection();
      }
    });

    document.getElementById("btn-book-selected-date").addEventListener("click", function () {
      var dateInput = document.getElementById("book-date");
      if (dateInput) {
        dateInput.value = calendarState.selectedDate;
      }
      var panel = document.getElementById("patient-booking-panel");
      if (panel && !panel.classList.contains("hidden")) {
        panel.scrollIntoView({ behavior: "smooth", block: "start" });
      }
    });

    document.getElementById("prescription-form").addEventListener("submit", handlePrescriptionSubmit);

    // Online Pharmacy Store
    var storeSearchInput = document.getElementById("store-search");
    storeSearchInput.addEventListener("input", function () {
      var val = this.value;
      filters.storeSearch = val;
      renderPharmacyStore();

      if (storeSearchDebounceId !== null) {
        window.clearTimeout(storeSearchDebounceId);
        storeSearchDebounceId = null;
      }
      var trimmed = val.trim();
      if (trimmed.length >= 2) {
        storeSearchDebounceId = window.setTimeout(function () {
          storeSearchDebounceId = null;
          savePharmacySearchTerm(trimmed);
        }, 450);
      }
    });
    storeSearchInput.addEventListener("keydown", function (e) {
      if (e.key === "Enter") {
        e.preventDefault();
        if (storeSearchDebounceId !== null) {
          window.clearTimeout(storeSearchDebounceId);
          storeSearchDebounceId = null;
        }
        savePharmacySearchTerm(this.value);
      }
    });
    storeSearchInput.addEventListener("blur", function () {
      if (storeSearchDebounceId !== null) {
        window.clearTimeout(storeSearchDebounceId);
        storeSearchDebounceId = null;
      }
      if (this.value.trim().length >= 2) {
        savePharmacySearchTerm(this.value);
      }
    });
    document.getElementById("store-recent-searches").addEventListener("click", function (e) {
      var clearBtn = e.target.closest("#btn-clear-recent-searches");
      if (clearBtn) {
        clearPharmacySearchHistory();
        return;
      }
      var chip = e.target.closest("[data-recent-search]");
      if (chip) {
        var term = chip.getAttribute("data-recent-search") || "";
        storeSearchInput.value = term;
        filters.storeSearch = term;
        savePharmacySearchTerm(term);
        renderPharmacyStore();
        storeSearchInput.focus();
      }
    });
    document.getElementById("store-category-filter").addEventListener("change", function () {
      filters.storeCategory = this.value;
      renderPharmacyStore();
    });
    document.getElementById("store-category-visual-nav").addEventListener("click", function (e) {
      var tile = e.target.closest("[data-visual-category]");
      if (!tile) return;
      filters.storeCategory = tile.getAttribute("data-visual-category");
      renderPharmacyStore();
    });
    document.getElementById("store-products-grid").addEventListener("click", function (e) {
      var addBtn = e.target.closest("[data-add-to-cart]");
      if (addBtn) {
        addToCart(addBtn.getAttribute("data-add-to-cart"));
      }
    });
    document.getElementById("cart-items").addEventListener("click", function (e) {
      var decBtn = e.target.closest("[data-cart-dec]");
      if (decBtn) {
        updateCartItemQty(decBtn.getAttribute("data-cart-dec"), -1);
        return;
      }
      var incBtn = e.target.closest("[data-cart-inc]");
      if (incBtn) {
        updateCartItemQty(incBtn.getAttribute("data-cart-inc"), 1);
      }
    });
    document.getElementById("btn-clear-cart").addEventListener("click", function () {
      cart = [];
      renderCart();
    });
    document.getElementById("btn-checkout-cart").addEventListener("click", handlePharmacyCheckout);

    // Pharmacist Inventory Portal
    document.getElementById("inventory-search").addEventListener("input", function () {
      filters.invSearch = this.value;
      renderInventoryPortal();
    });
    document.getElementById("inventory-filter-tabs").addEventListener("click", function (e) {
      var btn = e.target.closest("[data-inv-filter]");
      if (!btn) return;
      filters.invFilter = btn.getAttribute("data-inv-filter");
      var sibs = this.querySelectorAll(".segmented-tab");
      for (var k = 0; k < sibs.length; k++) {
        sibs[k].classList.toggle("is-active", sibs[k] === btn);
      }
      renderInventoryPortal();
    });
    document.getElementById("btn-add-medicine").addEventListener("click", function () {
      openMedicineModal(null);
    });
    document.getElementById("med-wholesale").addEventListener("input", updateNewMedExpensePreview);
    document.getElementById("med-stock").addEventListener("input", updateNewMedExpensePreview);
    document.getElementById("medicine-form").addEventListener("submit", handleMedicineFormSubmit);
    document.getElementById("inventory-tbody").addEventListener("click", function (e) {
      var restockBtn = e.target.closest("[data-restock-med]");
      if (restockBtn) {
        openRestockModal(restockBtn.getAttribute("data-restock-med"));
        return;
      }
      var editBtn = e.target.closest("[data-edit-med]");
      if (editBtn) {
        openMedicineModal(editBtn.getAttribute("data-edit-med"));
        return;
      }
      var delBtn = e.target.closest("[data-delete-med]");
      if (delBtn) {
        deleteMedicine(delBtn.getAttribute("data-delete-med"));
      }
    });
    document.getElementById("restock-qty").addEventListener("input", updateRestockTotalPreview);
    document.getElementById("restock-cost").addEventListener("input", updateRestockTotalPreview);
    document.getElementById("restock-form").addEventListener("submit", handleRestockSubmit);

    // Print & WhatsApp Modals
    document.getElementById("btn-trigger-print").addEventListener("click", function () {
      window.print();
    });
    document.getElementById("btn-copy-wa").addEventListener("click", function () {
      var text = document.getElementById("wa-message-body").textContent;
      if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(text).then(
          function () {
            showToast("Reminder text copied to clipboard.", "success");
          },
          function () {
            showToast("Copy supported in HTTPS/desktop browsers — you can select & copy manually.", "warning");
          }
        );
      } else {
        showToast("Reminder text ready to copy manually.", "info");
      }
    });
    document.getElementById("btn-send-wa").addEventListener("click", function () {
      if (activeWaAppt) {
        addAuditLog(
          currentUser.fullName,
          currentUser.role,
          "WhatsApp Reminder Simulated",
          "Dispatched appointment reminder to " + activeWaAppt.patientName + " (" + activeWaAppt.patientPhone + ").",
          "INFO"
        );
        autoSaveDatabase();
        closeModal("modal-whatsapp");
        showToast("Simulated WhatsApp reminder logged for " + activeWaAppt.patientName + ".", "success");
      }
    });

    // Clinic Branding Settings
    document.getElementById("branding-preset-grid").addEventListener("click", function (e) {
      var btn = e.target.closest("[data-brand-preset]");
      if (!btn) return;
      syncBrandingInputs(btn.getAttribute("data-brand-preset"));
    });
    document.getElementById("brand-color-picker").addEventListener("input", function () {
      syncBrandingInputs(this.value);
    });
    document.getElementById("brand-color-hex").addEventListener("input", function () {
      var normalized = normalizeHexColor(this.value);
      if (normalized) {
        syncBrandingInputs(normalized);
      }
    });
    document.getElementById("btn-save-branding").addEventListener("click", function () {
      var hexVal = document.getElementById("brand-color-hex").value;
      saveClinicBranding(normalizeHexColor(hexVal) || pendingBrandColor);
    });
    document.getElementById("btn-reset-branding").addEventListener("click", function () {
      saveClinicBranding(DEFAULT_BRAND_COLOR);
    });

    // Patient Camera Document Scanner & Reports
    document.getElementById("btn-open-camera-scan").addEventListener("click", function () {
      openDocumentScanModal(true);
    });
    document.getElementById("btn-upload-report-file").addEventListener("click", function () {
      openDocumentScanModal(false);
    });
    document.getElementById("btn-start-camera").addEventListener("click", startDeviceCamera);
    document.getElementById("btn-capture-photo").addEventListener("click", capturePhotoFromCamera);
    document.getElementById("btn-retake-photo").addEventListener("click", function () {
      pendingScannedDocument = null;
      document.getElementById("btn-save-scanned-doc").disabled = true;
      document.getElementById("doc-scan-preview-img").classList.add("hidden");
      document.getElementById("doc-scan-preview-img").removeAttribute("src");
      document.getElementById("doc-scan-preview-pdf").classList.add("hidden");
      document.getElementById("camera-empty-stage").classList.remove("hidden");
      document.getElementById("btn-retake-photo").classList.add("hidden");
      document.getElementById("btn-start-camera").classList.remove("hidden");
      startDeviceCamera();
    });
    document.getElementById("btn-pick-doc-file").addEventListener("click", function () {
      var input = document.getElementById("doc-scan-file-input");
      if (input) {
        input.value = "";
        input.click();
      }
    });
    document.getElementById("doc-scan-file-input").addEventListener("change", handleDocumentFilePicked);
    document.getElementById("document-scan-form").addEventListener("submit", handleDocumentScanSubmit);
    document.getElementById("patient-documents-list").addEventListener("click", function (e) {
      var viewBtn = e.target.closest("[data-view-pdoc]");
      if (viewBtn) {
        openPrintablePatientDocument(viewBtn.getAttribute("data-view-pdoc"));
        return;
      }
      var delBtn = e.target.closest("[data-delete-pdoc]");
      if (delBtn) {
        deletePatientDocument(delBtn.getAttribute("data-delete-pdoc"));
      }
    });
    document.getElementById("btn-print-full-records").addEventListener("click", openPrintableFullHealthRecords);

    // Patient Medication Reminders
    document.getElementById("toggle-med-reminders").addEventListener("change", function () {
      handleToggleMedicationReminders(this.checked);
    });
    document.getElementById("toggle-med-reminders-quick").addEventListener("change", function () {
      handleToggleMedicationReminders(this.checked);
    });
    document.getElementById("med-reminder-form").addEventListener("submit", handleAddMedicationReminderSubmit);
    document.getElementById("btn-import-rx-reminders").addEventListener("click", handleImportRxToReminders);
    document.getElementById("btn-test-med-reminder").addEventListener("click", triggerTestMedicationAlert);
    document.getElementById("med-reminders-list").addEventListener("click", function (e) {
      var takenBtn = e.target.closest("[data-mark-rem-taken]");
      if (takenBtn) {
        markReminderTaken(takenBtn.getAttribute("data-mark-rem-taken"));
        return;
      }
      var pauseBtn = e.target.closest("[data-toggle-rem-pause]");
      if (pauseBtn) {
        toggleReminderPause(pauseBtn.getAttribute("data-toggle-rem-pause"));
        return;
      }
      var delBtn = e.target.closest("[data-delete-rem]");
      if (delBtn) {
        deleteMedicationReminder(delBtn.getAttribute("data-delete-rem"));
      }
    });
    document.getElementById("med-reminder-badge-btn").addEventListener("click", function () {
      switchSection("patient-health");
      var panel = document.getElementById("patient-med-reminders-panel");
      if (panel) {
        panel.scrollIntoView({ behavior: "smooth", block: "start" });
      }
    });
    document.getElementById("btn-banner-mark-taken").addEventListener("click", function () {
      var banner = document.getElementById("med-reminder-alert-banner");
      var remId = banner ? banner.getAttribute("data-primary-rem-id") : "";
      markReminderTaken(remId);
    });
    document.getElementById("btn-banner-view-reminders").addEventListener("click", function () {
      switchSection("patient-health");
      var panel = document.getElementById("patient-med-reminders-panel");
      if (panel) {
        panel.scrollIntoView({ behavior: "smooth", block: "start" });
      }
    });
    document.getElementById("btn-banner-dismiss-alert").addEventListener("click", dismissDueReminderAlert);

    // Patient BMI Tracker
    document.getElementById("bmi-height-cm").addEventListener("input", updateBmiLivePreview);
    document.getElementById("bmi-weight-kg").addEventListener("input", updateBmiLivePreview);
    document.getElementById("bmi-entry-form").addEventListener("submit", handleBmiFormSubmit);
    document.getElementById("patient-bmi-history").addEventListener("click", function (e) {
      var delBtn = e.target.closest("[data-delete-bmi]");
      if (delBtn) {
        deleteBmiRecord(delBtn.getAttribute("data-delete-bmi"));
      }
    });

    // Patient Vitals Logger
    document.getElementById("vitals-systolic").addEventListener("input", updateVitalsLivePreview);
    document.getElementById("vitals-diastolic").addEventListener("input", updateVitalsLivePreview);
    document.getElementById("vitals-heart-rate").addEventListener("input", updateVitalsLivePreview);
    document.getElementById("vitals-entry-form").addEventListener("submit", handleVitalsFormSubmit);
    document.getElementById("patient-vitals-history").addEventListener("click", function (e) {
      var delBtn = e.target.closest("[data-delete-vital]");
      if (delBtn) {
        deleteVitalRecord(delBtn.getAttribute("data-delete-vital"));
      }
    });

    // Global Modal Close Handlers
    var closeBtns = document.querySelectorAll("[data-close-modal]");
    for (var m = 0; m < closeBtns.length; m++) {
      closeBtns[m].addEventListener("click", function () {
        var modalId = this.getAttribute("data-close-modal");
        if (modalId === "modal-document-scan") stopCameraStream();
        closeModal(modalId);
      });
    }
    var backdrops = document.querySelectorAll(".modal-backdrop");
    for (var b = 0; b < backdrops.length; b++) {
      backdrops[b].addEventListener("click", function (e) {
        if (e.target === this) {
          if (this.id === "modal-document-scan") stopCameraStream();
          this.classList.add("hidden");
        }
      });
    }
    document.addEventListener("keydown", function (e) {
      if (e.key === "Escape") {
        stopCameraStream();
        for (var k = 0; k < backdrops.length; k++) {
          backdrops[k].classList.add("hidden");
        }
      }
    });

    // Background Backup Freshness Check on Tab Focus
    document.addEventListener("visibilitychange", function () {
      if (document.visibilityState === "visible" && currentUser) {
        checkDatabaseBackupFreshness(0);
      }
    });

    // Redraw Canvas on Resize
    window.addEventListener("resize", function () {
      if (currentUser && activeSection === "admin-analytics") {
        drawProfitLossCanvas(calculateFinancialSummary());
      } else if (currentUser && activeSection === "patient-health") {
        drawPatientHealthCanvas(computePatientHealthAnalytics());
        drawPatientBmiCanvas(getPatientBmiRecords());
        drawPatientVitalsCanvas(getPatientVitalsRecords());
      }
    });
  }

  /* =========================================================
     14. INITIALIZATION
     ========================================================= */
  function init() {
    db = loadDatabaseFromStorage();
    // Danial-Medical-Center: one-time custom project update
    if (!db.settings) {
      db.settings = {};
    }

    if (!db.settings.customProjectUpdateV1) {

      // 1. Update Admin account
      var admin = db.users.find(function(u) {
        return u.id === "u-admin-1";
      });

      if (admin) {
        admin.username = "Danial";
        admin.passwordHash = sha256("Danial123");
        admin.fullName = "Dr. Fazlullah";
      }

      // 2. Update Doctor 1 login profile
      var doctorAccount = db.users.find(function(u) {
        return u.id === "u-doc-1";
      });

      if (doctorAccount) {
        doctorAccount.fullName = "Dr. Fazlullah";
      }

      // 3. Update Doctor 1 directory record
      var doctor1 = db.doctors.find(function(d) {
        return d.id === "doc-1";
      });

      if (doctor1) {
        doctor1.name = "Dr. Fazlullah";
        doctor1.degree = "FCPS Part(ii)";
        doctor1.specialty = "Gestro";
        doctor1.experience = 14;
        doctor1.fee = 3000;
      }

      // 4. Update Doctor 2
      var doctor2 = db.doctors.find(function(d) {
        return d.id === "doc-2";
      });

      if (doctor2) {
        doctor2.name = "Dr. Ikram Ullah";
        doctor2.degree = "MBBS, FCPS (Medicine)";
        doctor2.specialty = "Medicine";
        doctor2.experience = 8;
        doctor2.fee = 1500;
      }

      // 5. Update Doctor 3
      var doctor3 = db.doctors.find(function(d) {
        return d.id === "doc-3";
      });

      if (doctor3) {
        doctor3.name = "Dr. Ameer Hamza";
        doctor3.degree = "MBBS";
        doctor3.specialty = "Medicine";
        doctor3.experience = 7;
        doctor3.fee = 1500;
      }

      // Mark update as completed
      db.settings.customProjectUpdateV1 = true;

      // Save changes to encrypted browser database
      autoSaveDatabase(db);
    }
    
    ensureMedicationRemindersSchema(db);
    ensureBmiRecordsSchema(db);
    ensurePharmacySearchHistorySchema(db);
    ensureVitalsRecordsSchema(db);
    applyBrandTheme(getBrandColor());
    var todayMax = toLocalDateKey(new Date());
    var regDobEl = document.getElementById("reg-dob");
    var bookDobEl = document.getElementById("book-patient-dob");
    if (regDobEl) regDobEl.setAttribute("max", todayMax);
    if (bookDobEl) bookDobEl.setAttribute("max", todayMax);
    bindEvents();

    // Restore active session if present
    var savedSession = safeReadStorage(SESSION_KEY);
    if (savedSession) {
      try {
        var parsedSession = JSON.parse(savedSession);
        if (parsedSession && parsedSession.role) {
          currentUser = parsedSession;
          document.getElementById("auth-view").classList.add("hidden");
          document.getElementById("portal-view").classList.remove("hidden");
          var navItems = ROLE_NAV_CONFIG[currentUser.role] || ROLE_NAV_CONFIG.guest;
          activeSection = navItems[0].id;
          renderPortalChrome();
          switchSection(activeSection);
          startMedicationReminderTicker();
          startDatabaseBackupChecker(800);
          return;
        }
      } catch (e) {
        safeRemoveStorage(SESSION_KEY);
      }
    }
  }

  document.addEventListener("DOMContentLoaded", init);
})();
<<<<<<< HEAD
/* =========================================================
     15. DARK MODE, CUSTOM MEDICAL CURSOR, EMAIL OTP RESET & CALLS
     ========================================================= */
  var THEME_KEY = "margalla_medhub_theme_v1";
  var pendingOtpReset = null;
  var OFFICIAL_CLINIC_CONTACTS = {
    reception: "+92-51-5550101",
    emergency: "+92-300-5550199",
    pharmacy: "+92-321-5550198"
  };

  function applyThemeMode(mode) {
    var next = mode === "dark" ? "dark" : "light";
    document.documentElement.setAttribute("data-theme", next);
    safeWriteStorage(THEME_KEY, next);
    var label = next === "dark" ? "☀️ Light Mode" : "🌙 Dark Mode";
    var authBtn = document.getElementById("btn-toggle-theme-auth");
    var portalBtn = document.getElementById("btn-toggle-theme-portal");
    if (authBtn) authBtn.textContent = label;
    if (portalBtn) portalBtn.textContent = next === "dark" ? "☀️ Light" : "🌙 Dark";
  }

  function initCustomMedicalCursor() {
    var dot = document.getElementById("med-cursor-dot");
    var ring = document.getElementById("med-cursor-ring");
    if (!dot || !ring || window.matchMedia("(pointer: coarse)").matches) return;
    var mx = -100, my = -100, rx = -100, ry = -100;

    window.addEventListener("mousemove", function (e) {
      mx = e.clientX;
      my = e.clientY;
      dot.style.left = mx + "px";
      dot.style.top = my + "px";
      var interactive = e.target.closest("button, a, input, select, textarea, .doctor-card, .product-card");
      ring.classList.toggle("is-hover", Boolean(interactive));
    });

    function animateRing() {
      rx += (mx - rx) * 0.18;
      ry += (my - ry) * 0.18;
      ring.style.left = rx + "px";
      ring.style.top = ry + "px";
      requestAnimationFrame(animateRing);
    }
    requestAnimationFrame(animateRing);
  }

  function openForgotPasswordModal() {
    pendingOtpReset = null;
    document.getElementById("fp-step-1").classList.remove("hidden");
    document.getElementById("fp-step-2").classList.add("hidden");
    document.getElementById("fp-status").textContent =
      "Enter your registered email or username to receive a 6-digit verification code.";
    openModal("modal-forgot-password");
  }

  function handleSendResetOtp() {
    var identifier = document.getElementById("fp-email-or-user").value.trim().toLowerCase();
    var targetUser = null;
    for (var i = 0; i < db.users.length; i++) {
      var u = db.users[i];
      var uEmail = (u.email || (u.username + "@danialmedical.pk")).toLowerCase();
      if (u.username.toLowerCase() === identifier || uEmail === identifier) {
        targetUser = u;
        break;
      }
    }
    if (!targetUser) {
      showToast("No account found matching that email or username.", "error");
      return;
    }
    var code = String(Math.floor(100000 + Math.random() * 900000));
    var resolvedEmail = targetUser.email || (targetUser.username + "@danialmedical.pk");
    pendingOtpReset = { userId: targetUser.id, email: resolvedEmail, code: code, expiresAt: Date.now() + 10 * 60 * 1000 };
    document.getElementById("fp-step-1").classList.add("hidden");
    document.getElementById("fp-step-2").classList.remove("hidden");
    document.getElementById("fp-status").innerHTML =
      "Verification code sent to <strong>" + escapeHtml(resolvedEmail) + "</strong> (Offline Demo OTP: <span class=\"mono\">" + code + "</span>).";
    addAuditLog(targetUser.fullName, targetUser.role, "Password Reset OTP Issued", "OTP generated for " + resolvedEmail, "SECURITY");
    autoSaveDatabase();
  }

  function handleVerifyAndResetPassword() {
    if (!pendingOtpReset) return;
    var code = document.getElementById("fp-otp-code").value.trim();
    var newPass = document.getElementById("fp-new-password").value;
    var confirmPass = document.getElementById("fp-confirm-password").value;

    if (Date.now() > pendingOtpReset.expiresAt) {
      showToast("OTP expired. Please request a new code.", "error");
      return;
    }
    if (code !== pendingOtpReset.code) {
      showToast("Invalid 6-digit verification code.", "error");
      return;
    }
    if (newPass.length < 4 || newPass !== confirmPass) {
      showToast("Passwords must match and be at least 4 characters.", "error");
      return;
    }
    var user = findById(db.users, pendingOtpReset.userId);
    if (!user) return;
    user.passwordHash = sha256(newPass);
    addAuditLog(user.fullName, user.role, "Password Reset Completed", "Reset via email OTP verification.", "SECURITY");
    autoSaveDatabase();
    closeModal("modal-forgot-password");
    showToast("Password updated! You can now sign in with your new password.", "success");
  }
=======
>>>>>>> 4f7a75d13c23d87fcd36c69f0d28526b11b01553

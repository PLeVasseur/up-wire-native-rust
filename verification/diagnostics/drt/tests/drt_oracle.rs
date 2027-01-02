// SPDX-License-Identifier: Apache-2.0
//! Integration tests for the `up-wire-native` Rust-vs-Lean DRT harness.

use up_wire_native_diag_drt::{
    DEFAULT_SEED, TOTAL_VECTORS, default_oracle_path, generate_corpus, run_full_drt,
    verify_comparator_negative_control,
};

#[test]
fn drt_corpus_and_comparator_negative_control() -> Result<(), String> {
    let corpus = generate_corpus(DEFAULT_SEED)?;
    if corpus.len() != TOTAL_VECTORS {
        return Err(format!(
            "expected {TOTAL_VECTORS} DRT vectors, got {}",
            corpus.len()
        ));
    }
    // Verify corpus exercises both accept and reject outcomes across all 8 categories.
    let required_markers = [
        ("geom ok", "geom ", " ok "),
        ("geom err_layout", "geom ", " err_layout"),
        ("setup ok", "setup ", " ok "),
        ("setup err_identifier", "setup ", " err_identifier "),
        ("setup err_extent", "setup ", " err_extent "),
        ("setup err_path", "setup ", " err_path "),
        ("setup err_spans", "setup ", " err_spans "),
        ("setup profile_wrap", "setup ", " err_path ok"),
        ("access err_storage", "access ", " err_storage "),
        ("access profile_legal", "access ", " ok 1 1 1 "),
        ("access rejected", "access ", " ok 0 0 na "),
        ("branch err_length", "branch ", " err_length "),
        ("branch header_only", "branch ", " header_only "),
        ("wait expired", "wait ", " expired "),
        ("wait success", "wait ", " success "),
        ("pipe frame_err_storage", "pipe ", " frame_err_storage"),
        ("pipe lease issued", "pipe ", " lease:"),
        ("pipe protected_profile", "pipe ", ":protected_profile "),
        ("pipe screen error", "pipe ", " scr_err:"),
        ("pipe precopy error", "pipe ", " pre_err:"),
        ("pipe postcopy error", "pipe ", " post_err:"),
        ("pipe unscreened refused", "pipe ", " unscr_refused"),
        ("tx ok", "tx ", " ok:"),
        ("tx err", "tx ", " err"),
        ("prot ok", "prot ", " ok:"),
        ("prot corrupt", "prot ", " err:wire_corrupt"),
        ("prot undeclared", "prot ", " err:wire_undeclared_id"),
        (
            "prot identity mismatch",
            "prot ",
            " err:wire_identity_mismatch",
        ),
        ("prot misaddressed", "prot ", " err:misaddressed"),
        ("prot stale", "prot ", " err:stale"),
        ("prot wrong_call", "prot ", " err:wrong_call"),
        ("prot outer_status", "prot ", " err:outer_status"),
        ("prot non_value_failed", "prot ", " err:non_value_failed"),
        ("prot non_value_final", "prot ", " err:non_value_final"),
        (
            "prot non_value_advisory",
            "prot ",
            " err:non_value_advisory",
        ),
        ("prot plain_profile", "prot ", " err:plain_profile"),
    ];
    for (label, prefix, needle) in required_markers {
        let hit = corpus
            .iter()
            .any(|c| c.rust_verdict.starts_with(prefix) && c.rust_verdict.contains(needle));
        if !hit {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix}...{needle})"
            ));
        }
    }
    verify_comparator_negative_control(&corpus)?;
    Ok(())
}

#[test]
#[ignore = "needs Lean oracle"]
fn drt_live_rust_vs_lean_oracle() -> Result<(), String> {
    let oracle = default_oracle_path();
    let required = std::env::var("UP_WIRE_NATIVE_DRT_REQUIRE")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);

    if !oracle.is_file() {
        if required {
            return Err(format!(
                "UP_WIRE_NATIVE_DRT_REQUIRE=1 but Lean oracle binary is missing at {}",
                oracle.display()
            ));
        }
        return Err(format!(
            "Lean oracle binary is missing at {} (build proofs/.lake/build/bin/up-wire-native-drt or set UP_WIRE_NATIVE_DRT_BIN)",
            oracle.display()
        ));
    }

    let (report, live_neg) = run_full_drt(&oracle, DEFAULT_SEED)?;
    if report.matched != TOTAL_VECTORS || !report.divergences.is_empty() || live_neg != 4 {
        return Err(format!(
            "unexpected DRT summary: matched={}/{}, divergences={}, live_neg={live_neg}",
            report.matched,
            report.total,
            report.divergences.len()
        ));
    }
    Ok(())
}

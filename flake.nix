{
  description = "ConLean — Formal specification of Lean 4's kernel type theory and consistency statement";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
  };

  outputs =
    { self, nixpkgs }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
    in
    {
      packages = forAllSystems (pkgs: rec {
        conlean = pkgs.stdenv.mkDerivation {
          pname = "conlean";
          version = "0.1.0";
          src = pkgs.lib.cleanSourceWith {
            src = ./.;
            filter =
              path: type:
              let
                base = baseNameOf (toString path);
              in
              base != ".lake" && base != "result" && base != ".git";
          };

          nativeBuildInputs = [ pkgs.lean4 ];

          buildPhase = ''
            runHook preBuild
            export HOME="$TMPDIR"
            lake build
            runHook postBuild
          '';

          installPhase = ''
            runHook preInstall
            mkdir -p "$out/lib/lean"
            cp -r .lake/build/lib/lean/* "$out/lib/lean/"
            runHook postInstall
          '';
        };

        default = conlean;
      });

      checks = forAllSystems (pkgs: {
        build-and-verify = pkgs.stdenv.mkDerivation {
          name = "conlean-check";
          src = pkgs.lib.cleanSourceWith {
            src = ./.;
            filter =
              path: type:
              let
                base = baseNameOf (toString path);
              in
              base != ".lake" && base != "result" && base != ".git";
          };

          nativeBuildInputs = [ pkgs.lean4 ];

          buildPhase = ''
            export HOME="$TMPDIR"
            lake build
            lake build ConLean.BigExamples
            lake build conlean-check
            lake exe conlean-check fast | tee -a check.log
            lake env lean --stdin <<'EOF' | tee -a check.log
            import ConLean
            #check @ConLean.ConLean
            #print axioms ConLean.ConLean
            #print axioms ConLean.conLean_implies_bounded
            #print axioms ConLean.falseBlock_wf
            #print axioms ConLean.iffBlock_wf
            #print axioms ConLean.eqBlock_wf
            #print axioms ConLean.nonemptyBlock_wf
            #print axioms ConLean.natBlock_wf
            #print axioms ConLean.propext_type_wf
            #print axioms ConLean.quotSound_type_wf
            #print axioms ConLean.classicalChoice_type_wf
            #print axioms ConLean.poly_id_derivation
            #print axioms ConLean.ex_falso_derivation
            #print axioms ConLean.iff_mp_proj_derivation
            #print axioms ConLean.nat_lit_one_defeq
            #print axioms ConLean.unsoundTwoPoly_rejected
            #print axioms ConLean.Tests.evenOddBlock_wf
            #print axioms ConLean.Tests.evenOdd_mutual_iota
            #print axioms ConLean.Tests.sigmaBlock_wf
            #print axioms ConLean.Tests.sigma_struct_eta
            #print axioms ConLean.Tests.accBlock_wf
            #print axioms ConLean.Tests.eq_K_reduction
            #print axioms ConLean.Tests.unsoundNegative_rejected
            #print axioms ConLean.GodelWall.conLean_bound1_pure_consistent
            #print axioms ConLean.FiniteUniv.conLeanBoundedDefs_1
            #print axioms ConLean.FiniteUniv.conLeanBoundedDefs_2
            #print axioms ConLean.FiniteUniv.conLeanBoundedDefs_3
            #print axioms ConLean.FiniteUniv.conLeanBoundedDefs_4
            EOF
            if grep -q "sorryAx" check.log; then
              echo "ERROR: sorryAx detected in ConLean proofs!"
              exit 1
            fi
          '';

          installPhase = ''
            mkdir -p "$out"
            cp check.log "$out/check.log"
          '';
        };
      });

      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          packages = [ pkgs.lean4 ];
        };
      });

      formatter = forAllSystems (pkgs: pkgs.nixfmt);
    };
}

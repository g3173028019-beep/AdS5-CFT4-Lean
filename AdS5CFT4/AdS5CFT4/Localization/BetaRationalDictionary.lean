import AdS5CFT4.Localization.BetaClockVacua
import AdS5CFT4.Localization.BetaD5Probe
/-! # Same rational denominator in the actual gauge and wrapped-D5 branches
Use the same real β=γ=m/n in the two selected physical conventions.
The gauge q=e^(−2πiβ) is exactly Mathlib χ(−m) on Z/n, so the
previous actual finite-colour rational clock vacuum and determinant
obstruction are genuinely evaluated at that phase. The wrapped-D5
no-force flux quantization independently gives the same divisibility
of D3 charge. For minimal n colours, D5 charge m, both actual zero
energies are proved, not merely equality of formal charge labels.
-/
open Matrix ZMod Real AddChar
noncomputable section
namespace AdS5CFT4.Localization.BetaRationalDictionary
open BetaMonomial BetaClockVacua BetaRankObstruction BetaD5Probe BetaWrappedTorus
open BetaSuperpotential

theorem phase_exact(m n:ℕ)[NeZero n]:
    phase (gamma m n)=χ (-(m:ZMod n)):=by
  unfold phase gamma χ
  have H:=stdAddChar_coe (N:=n) (-(m:ℤ))
  push_cast at H
  rw [H]
  push_cast
  congr 1
  ring

theorem primitive {m n:ℕ}(P:Nat.Coprime m n):IsUnit (-(m:ZMod n)):=
  ((ZMod.isUnit_iff_coprime m n).2 P).neg

theorem actual_gauge_rank {d m n:ℕ}[NeZero n](P:Nat.Coprime m n)
    {X Y:Matrix (Fin d) (Fin d) ℂ}(X0:X.det≠0)(Y0:Y.det≠0)
    (E:X*Y=phase (gamma m n) •(Y*X)):n∣d:=by
  rw [phase_exact] at E
  exact rational_rank (primitive P) X0 Y0 E

theorem actual_both_minimal {m n:ℕ}[NeZero n](M:0<m)(N:1<n)(P:Nat.Coprime m n)
    (x y z:ℂ)(a b c:ℝ)(A0:0≤a)(B0:0≤b)(C0:0≤c)(D:0<areaSq a b c):
    energy (phase (gamma m n)) (x •clock (-(m:ZMod n))) (y •S) (z •T (-(m:ZMod n)))=0 ∧
    trace (x •clock (-(m:ZMod n)))=0 ∧trace (y •(S (n:=n)))=0 ∧trace (z •T (-(m:ZMod n)))=0 ∧
    action a b c (gamma m n) (flux n m)=0:=by
  haveI:Fact (1<n):=⟨N⟩
  have K:-(m:ZMod n)≠0:=(primitive P).ne_zero
  obtain ⟨G,X,Y,Z⟩:=actual_traceless_vacua _ K N x y z
  rw [phase_exact]
  refine ⟨G,X,Y,Z,?_⟩
  simpa using actual_rational_probe M (by omega :0<n) (by decide:0<1) A0 B0 C0 D

#print axioms phase_exact
#print axioms actual_gauge_rank
#print axioms actual_both_minimal
end AdS5CFT4.Localization.BetaRationalDictionary

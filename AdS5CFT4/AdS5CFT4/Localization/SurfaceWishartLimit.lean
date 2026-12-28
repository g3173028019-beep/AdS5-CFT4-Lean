import AdS5CFT4.Localization.SurfaceWishartEuler
import Mathlib.Analysis.SpecificLimits.Basic
/-! Actual rectangular Wishart fixed-degree planar limit at arbitrary
moving block ranks m_N,n_N with finite limiting fractions. The finite
permutation formula and the independently proved cycle inequality
select precisely the degree-(k+1) color terms, without assuming a
planar diagram classification or interchanging unbounded moments. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceWishart
open AdS5CFT4.Protected.ColorLoops

def planarMoment(k:ℕ)(α β:ℝ):ℝ:=
  ∑p:Equiv.Perm (Fin k),if cycles p+cycles (rowPerm k p)=k+1 then α^cycles (rowPerm k p)*β^cycles p else 0
lemma term_limit(m n:ℕ→ℕ){α β:ℝ}(M:Tendsto (fun N:ℕ↦(m N:ℝ)/N) atTop (𝓝 α))
    (Nlim:Tendsto (fun N:ℕ↦(n N:ℝ)/N) atTop (𝓝 β)){a b d:ℕ}(H:a+b≤d):
    Tendsto (fun N:ℕ↦(m N:ℝ)^a*(n N:ℝ)^b/(N:ℝ)^d) atTop
      (𝓝 (if a+b=d then α^a*β^b else 0)):=by
  have T: Tendsto (fun N:ℕ↦((N:ℝ)⁻¹)^(d-(a+b))) atTop
      (𝓝 (if a+b=d then 1 else 0)):=by
    have L:= (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).pow (d-(a+b))
    by_cases E:a+b=d
    · simpa [E] using L
    · have F:d-(a+b)≠0:=by omega
      simpa [E,F] using L
  have L:=((M.pow a).mul (Nlim.pow b)).mul T
  have R:α^a*β^b*(if a+b=d then (1:ℝ) else 0)=(if a+b=d then α^a*β^b else 0):=by split_ifs <;>ring
  rw [R] at L
  apply L.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N N0
  have D:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by omega)
  simp only [Pi.mul_apply,div_pow,inv_pow]
  rw [show d=a+b+(d-(a+b)) by omega,pow_add,pow_add]
  field_simp [D]
  rw [Nat.add_sub_cancel_left]

theorem normalized_limit(m n:ℕ→ℕ){α β:ℝ}(M:Tendsto (fun N:ℕ↦(m N:ℝ)/N) atTop (𝓝 α))
    (Nlim:Tendsto (fun N:ℕ↦(n N:ℝ)/N) atTop (𝓝 β)){k:ℕ}(K:0<k):
    Tendsto (fun N:ℕ↦(moment (m N) (n N) k).re/(N:ℝ)^(k+1)) atTop (𝓝 (planarMoment k α β)):=by
  have F(p:Equiv.Perm (Fin k)):=term_limit m n M Nlim (a:=cycles (rowPerm k p)) (b:=cycles p) (d:=k+1)
    (by rw [add_comm];exact planar_bound K p)
  have T:=tendsto_finsetSum (univ:Finset (Equiv.Perm (Fin k))) (fun p _↦F p)
  simp_rw [show ∀p:Equiv.Perm (Fin k),cycles (rowPerm k p)+cycles p= cycles p+cycles (rowPerm k p) by intro p;omega] at T
  change Tendsto _ _ (𝓝 (planarMoment k α β)) at T
  apply T.congr
  intro N
  have E:moment (m N) (n N) k=((∑p:Equiv.Perm (Fin k),(m N:ℝ)^cycles (rowPerm k p)*(n N:ℝ)^cycles p):ℝ):=by
    rw [finite_exact K]
    push_cast
    rfl
  rw [E,Complex.ofReal_re,sum_div]

#print axioms normalized_limit
end AdS5CFT4.Localization.SurfaceWishart

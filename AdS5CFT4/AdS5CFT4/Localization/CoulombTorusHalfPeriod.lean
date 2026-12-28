import AdS5CFT4.Localization.CoulombTorusDecompactify
import Mathlib.Analysis.Normed.Group.Tannery
/-! Other three Weyl fixed points of the rank-one compact
moduli torus. For any half lattice label not divisible by two,
the actual protected coefficient is absolutely finite at
zero noncompact separation, because the shifted image set
is an injective sublattice of nonzero doubled labels.
The actual a→0+ limit is dominated by this summable family.
This is a selected protected coefficient check, not a proof
of the absence of all other light degrees of freedom. -/
noncomputable section
open Real Complex UpperHalfPlane Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CoulombTorus
open IIBR4Lattice (Lattice)

def halfCenter(τ:ℍ)(w:Lattice):ℂ:=period τ w/2
def doubledIndex(w v:Lattice):Lattice:=fun i=>w i-2*v i
theorem doubled_injective(w:Lattice):Function.Injective (doubledIndex w):=by
  intro v u E
  funext i
  have J:=congrFun E i
  unfold doubledIndex at J
  omega
theorem doubled_nonzero{w:Lattice}(O:∃i:Fin 2,¬(2:ℤ)∣w i)(v:Lattice):doubledIndex w v≠0:=by
  intro E
  obtain ⟨i,I⟩:=O
  apply I
  have J:=congrFun E i
  change w i-2*v i=0 at J
  exact ⟨v i,by omega⟩
theorem half_diff(τ:ℍ)(w v:Lattice):
    halfCenter τ w-period τ v=period τ (doubledIndex w v)/2:=by
  unfold halfCenter period doubledIndex
  push_cast
  ring

theorem half_term_zero(p:ℕ)(τ:ℍ){b:ℝ}(B:0 < b){w:Lattice}
    (O:∃i:Fin 2,¬(2:ℤ)∣w i)(v:Lattice):
    term p τ 0 b (halfCenter τ w) v=(4*τ.im/b)^p*(1/‖period τ (doubledIndex w v)‖^(2*p)):=by
  have E:‖period τ (doubledIndex w v)‖≠0:=norm_ne_zero_iff.mpr (period_nonzero τ (doubled_nonzero O v))
  unfold term den
  rw [zero_add,half_diff,norm_div]
  norm_num
  simp only [div_pow,mul_pow,←pow_mul]
  field_simp [B.ne',τ.im_pos.ne',E]
  <;>ring
  rw [Nat.mul_comm p 2,pow_mul]
  norm_num

theorem half_finite(p:ℕ)(P:2≤p)(τ:ℍ){b:ℝ}(B:0 < b){w:Lattice}
    (O:∃i:Fin 2,¬(2:ℤ)∣w i):
    Summable (term p τ 0 b (halfCenter τ w)):=by
  exact (((lattice_power_summable p P τ).comp_injective (doubled_injective w)).mul_left _).congr
    (fun v=>(half_term_zero p τ B O v).symm)

theorem half_den_pos(τ:ℍ){b:ℝ}(B:0 < b){w:Lattice}(O:∃i:Fin 2,¬(2:ℤ)∣w i)(v:Lattice):
    0 < den τ 0 b (halfCenter τ w) v:=by
  unfold den
  rw [half_diff,zero_add,norm_div]
  have Q:0 < ‖period τ (doubledIndex w v)‖:=norm_pos_iff.mpr (period_nonzero τ (doubled_nonzero O v))
  have :=τ.im_pos
  rw [show ‖(2:ℂ)‖=2 by norm_num]
  positivity

theorem half_limit(p:ℕ)(P:2≤p)(τ:ℍ){b:ℝ}(B:0 < b){w:Lattice}(O:∃i:Fin 2,¬(2:ℤ)∣w i):
    Tendsto (fun a:ℝ=>sum p τ a b (halfCenter τ w)) (𝓝[>] (0:ℝ))
      (𝓝 (sum p τ 0 b (halfCenter τ w))):=by
  unfold sum
  apply tendsto_tsum_of_dominated_convergence (bound:=term p τ 0 b (halfCenter τ w))
    (half_finite p P τ B O)
  · intro i
    have D:ContinuousAt (fun a:ℝ=>den τ a b (halfCenter τ w) i) 0:=by unfold den;fun_prop
    have H:ContinuousAt (fun a:ℝ=>term p τ a b (halfCenter τ w) i) 0:=
      continuousAt_const.div (D.pow p) (pow_ne_zero p (half_den_pos τ B O i).ne')
    exact H.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with a A i
    have D:=half_den_pos τ B O i
    have L:den τ 0 b (halfCenter τ w) i≤den τ a b (halfCenter τ w) i:=by
      unfold den;have :=A.out;linarith
    have K:0 < den τ a b (halfCenter τ w) i:=lt_of_lt_of_le D L
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < term p τ a b (halfCenter τ w) i by unfold term;positivity)]
    unfold term
    exact one_div_le_one_div_of_le (pow_pos D _) (pow_le_pow_left₀ D.le L _)

theorem weyl_even(p:ℕ)(τ:ℍ)(a b:ℝ)(Z:ℂ):sum p τ a b (-Z)=sum p τ a b Z:=by
  have E(i:Lattice):term p τ a b (-Z) i=term p τ a b Z (-i):=by
    unfold term den period
    simp only [Pi.neg_apply,Int.cast_neg]
    congr 3
    rw [←norm_neg]
    congr 1
    ring
  unfold sum
  simp_rw [E]
  exact (Equiv.neg Lattice).tsum_eq (term p τ a b Z)

#print axioms half_finite
#print axioms half_limit
#print axioms weyl_even
end AdS5CFT4.Localization.CoulombTorus

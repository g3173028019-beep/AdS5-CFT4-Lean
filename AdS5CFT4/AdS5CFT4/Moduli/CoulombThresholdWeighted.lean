import AdS5CFT4.Moduli.CoulombThresholdDirection
/-! Actual finite weighted spectral cusp. Weight may depend on any
physical probe polarization, but is independent of invariant energy.
Only isolated mass thresholds will be inverted individually. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Set Finset
open scoped Topology BigOperators
def weightedSpectrum{ι:Type*}[Fintype ι](m w:ι→ℝ)(c s:ℝ):ℝ:=
 c+∑r:ι,w r*threshold (m r) s
def weightedCusp{ι:Type*}[Fintype ι](m w:ι→ℝ)(c S h:ℝ):ℝ:=
 (weightedSpectrum m w c (S+h)-weightedSpectrum m w c S)/sqrt h
def weightedAt{ι:Type*}[Fintype ι](m w:ι→ℝ)(S:ℝ):ℝ:=
 ∑r:ι,if 4*(m r)^2=S then w r else 0
lemma weighted_finite_limit{ι:Type*}(I:Finset ι)(m w:ι→ℝ){S:ℝ}(H:0<S):
 Tendsto (fun h:ℝ=>∑r∈I,w r*physicalCusp (m r) S h) (𝓝[>]0)
  (𝓝 (∑r∈I,w r*(if 4*(m r)^2=S then 1/(16*π^2*sqrt S) else 0))):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simp
 | @insert r I hi IH=>
   simp only [sum_insert hi]
   exact ((actual_single_mass_cusp (m r) H).const_mul (w r)).add IH
theorem actual_weighted_cusp{ι:Type*}[Fintype ι](m w:ι→ℝ)(c:ℝ){S:ℝ}(H:0<S):
 Tendsto (weightedCusp m w c S) (𝓝[>]0) (𝓝 (weightedAt m w S/(16*π^2*sqrt S))):=by
 have A:=weighted_finite_limit (univ:Finset ι) m w H
 have P:(fun h:ℝ=>∑r:ι,w r*physicalCusp (m r) S h)=weightedCusp m w c S:=by
  funext h
  unfold physicalCusp weightedCusp weightedSpectrum
  simp only [←mul_div_assoc,←sum_div,mul_sub,sum_sub_distrib]
  ring
 rw [P] at A
 have E:(∑r:ι,w r*(if 4*(m r)^2=S then 1/(16*π^2*sqrt S) else 0))=
      weightedAt m w S/(16*π^2*sqrt S):=by
  unfold weightedAt
  rw [sum_div]
  apply sum_congr rfl
  intro r _
  by_cases R:4*(m r)^2=S <;>simp [R,div_eq_mul_inv]
 rw [E] at A
 exact A
theorem unique_weighted_at{ι κ:Type*}[Fintype ι][Fintype κ](m w:ι→ℝ)(n z:κ→ℝ)(c d:ℝ)
 (E:∀s>0,weightedSpectrum m w c s=weightedSpectrum n z d s){S:ℝ}(H:0<S):
 weightedAt m w S=weightedAt n z S:=by
 have J:weightedCusp m w c S=ᶠ[𝓝[>]0]weightedCusp n z d S:=by
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h hh
  have A:0<h:=hh
  unfold weightedCusp
  rw [E S H,E (S+h) (add_pos H A)]
 have A:=actual_weighted_cusp m w c H
 have B:=actual_weighted_cusp n z d H
 have Q:=tendsto_nhds_unique (A.congr' J) B
 have P:16*π^2*sqrt S≠0:=by positivity
 field_simp [P] at Q
 exact Q
theorem isolated_root_weight{ι:Type*}[Fintype ι](m w:ι→ℝ)(r:ι){S:ℝ}
 (R:4*(m r)^2=S)(unique:∀p:ι,4*(m p)^2=S→p=r):
 weightedAt m w S=w r:=by
 classical
 unfold weightedAt
 rw [sum_eq_single r]
 · simp [R]
 · intro p _ hp
   simp [show 4*(m p)^2≠S from fun E=>hp (unique p E)]
 · intro H;exact (H (mem_univ r)).elim
#print axioms actual_weighted_cusp
#print axioms isolated_root_weight
end AdS5CFT4.Moduli.CoulombThreshold

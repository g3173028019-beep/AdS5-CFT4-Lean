import AdS5CFT4.Perturbative.HexagonPhysicalFactor

/-! The hexagon normalization i/res f is not an independently
assigned measure: it is the actual diagonal residue readout above.
On the physical real rapidity sheet it is real, strictly positive
and at most one, for arbitrary finite positive coupling. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hexagon
open Complex Filter QSC.SmallSpin
open scoped ComplexConjugate Topology

def measure (g u : ℝ) : ℝ :=
  (1-‖(xp g u)⁻¹‖^2)^2/‖1-((xp g u)⁻¹)^2‖^2

theorem inverse_mod_lt (g u : ℝ) (G : 0<g) : ‖(xp g u)⁻¹‖<1 := by
  rw [norm_inv]
  exact (inv_lt_one₀ (by have := (xp_spec g u G).1; positivity)).mpr (xp_spec g u G).1

theorem inverse_square_ne (g u : ℝ) (G : 0<g) : 1-((xp g u)⁻¹)^2≠0 := by
  have H:=Zne (xp_spec g u G).1 (xp_spec g u G).1
  simpa [Z,pow_two] using H

theorem R_diagonal (g u : ℝ) :
    R g u u=(‖1-((xp g u)⁻¹)^2‖^2:ℝ)/((1-‖(xp g u)⁻¹‖^2)^2:ℝ) := by
  unfold R Z xm
  rw [sigma_diag,mul_one]
  have E : (conj (xp g u))⁻¹=conj ((xp g u)⁻¹):=(map_inv₀ _ _).symm
  rw [E]
  let a := (xp g u)⁻¹
  change (1-conj a*conj a)*(1-a*a)/(1-conj a*a)^2=_
  rw [show 1-conj a*conj a=conj (1-a*a) by simp,
    Complex.conj_mul',Complex.conj_mul',←pow_two]
  push_cast
  norm_num [a]

theorem measure_actual (g u : ℝ) :
    I/(I*R g u u)=(measure g u:ℂ) := by
  rw [R_diagonal]
  unfold measure
  push_cast
  simp [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_assoc]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem measure_pos (g u : ℝ) (G : 0<g) :
    0<measure g u := by
  have P:=inverse_mod_lt g u G
  have N : 0<1-‖(xp g u)⁻¹‖^2:=by nlinarith [norm_nonneg ((xp g u)⁻¹)]
  have J : 0<‖1-((xp g u)⁻¹)^2‖:=norm_pos_iff.mpr (inverse_square_ne g u G)
  unfold measure
  positivity

theorem measure_le_one (g u : ℝ) (G : 0<g) :
    measure g u≤1 := by
  have P:=inverse_mod_lt g u G
  have N : 0<1-‖(xp g u)⁻¹‖^2:=by nlinarith [norm_nonneg ((xp g u)⁻¹)]
  have J : 0<‖1-((xp g u)⁻¹)^2‖:=norm_pos_iff.mpr (inverse_square_ne g u G)
  have K:=norm_sub_norm_le (1:ℂ) (((xp g u)⁻¹)^2)
  rw [norm_one,norm_pow] at K
  unfold measure
  exact (div_le_one (sq_pos_of_pos J)).mpr (pow_le_pow_left₀ N.le K 2)

theorem measured_residue (g u : ℝ) (G : 0<g) :
    Tendsto (fun v=>((v-u:ℝ):ℂ)*f g u v) (𝓝[≠] u) (𝓝 (I/(measure g u:ℂ))) := by
  have M:measure g u≠0 := (measure_pos g u G).ne'
  have N : I*R g u u≠0 :=mul_ne_zero Complex.I_ne_zero (Rne g u u G)
  have E:=measure_actual g u
  have H:(I*R g u u)=(I/(measure g u:ℂ)):=by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr M)).mpr
    rw [←E]
    field_simp [N,Rne g u u G]
  rw [←H]
  exact actual_f_residue g u G

theorem inverse_zero_limit (u : ℝ) :
    Tendsto (fun g=>(xp g u)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have T : Tendsto (fun g:ℝ=>4*g) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H : Tendsto (fun g:ℝ=>g) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using H.const_mul 4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
    (Eventually.of_forall (fun _=>norm_nonneg _))
  filter_upwards [self_mem_nhdsWithin] with g hg
  have H:=exterior_inv_bound g ((u:ℂ)+I/2) (show 0<g from hg) (by norm_num [Complex.add_im,Complex.div_im])
  change ‖(exterior g ((u:ℂ)+I/2))⁻¹‖≤4*g
  exact H.trans_eq (by norm_num [Complex.add_im,Complex.div_im] <;> ring)

theorem measure_weak_limit (u : ℝ) :
    Tendsto (fun g=>measure g u) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have H:=inverse_zero_limit u
  have A:=((tendsto_const_nhds (x:=1) (f:=𝓝[>] (0:ℝ))).sub (H.norm.pow 2)).pow 2
  have B:=((tendsto_const_nhds (x:=(1:ℂ)) (f:=𝓝[>] (0:ℝ))).sub (H.pow 2)).norm.pow 2
  have E := A.div B (by simp)
  change Tendsto (fun g=>measure g u) (𝓝[>] (0:ℝ)) (𝓝 (((1-‖(0:ℂ)‖^2)^2)/‖1-(0:ℂ)^2‖^2)) at E
  simpa using E

#print axioms measured_residue
#print axioms measure_pos
#print axioms measure_le_one
#print axioms measure_weak_limit
end AdS5CFT4.Perturbative.Hexagon

import AdS5CFT4.Perturbative.QSCSmallSpinExteriorRoot

/-! Real physical rapidity chart on the two shifted cuts of the
finite-coupling SL(2) hexagon, arXiv:1505.06745 Eq.(3).
Existence is the previously checked exterior branch at u+i/2;
the conjugate branch is the lower root. Both are actual solutions
at all real u and finite g>0 (not only Re u>2g). -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hexagon
open Complex Filter
open QSC.SmallSpin
open scoped ComplexConjugate Topology

def xp (g u : ℝ) := exterior g ((u:ℂ)+I/2)
def xm (g u : ℝ) := conj (xp g u)

theorem xp_spec (g u : ℝ) (G : 0<g) :
    1<‖xp g u‖ ∧ uniformU g (xp g u)=(u:ℂ)+I/2 := by
  apply exterior_spec _ _ G
  norm_num [Complex.add_im,Complex.div_im,Complex.I_im]

theorem xm_spec (g u : ℝ) (G : 0<g) :
    1<‖xm g u‖ ∧ uniformU g (xm g u)=(u:ℂ)-I/2 := by
  obtain ⟨N,E⟩ := xp_spec g u G
  refine ⟨by simpa [xm] using N,?_⟩
  have T:=congrArg conj E
  have Z:conj (2:ℂ)=2:=by apply Complex.ext <;> norm_num [Complex.conj_re,Complex.conj_im]
  simpa [uniformU,xm,map_add,map_mul,map_inv₀,map_div₀,Complex.conj_ofReal,sub_eq_add_neg,Z,neg_div] using T

theorem xp_ne (g u : ℝ) (G : 0<g) : xp g u≠0 :=
  norm_pos_iff.mp ((show (0:ℝ)<1 by norm_num).trans (xp_spec g u G).1)
theorem xm_ne (g u : ℝ) (G : 0<g) : xm g u≠0 :=
  norm_pos_iff.mp ((show (0:ℝ)<1 by norm_num).trans (xm_spec g u G).1)

theorem uniform_difference (g : ℝ) {x y : ℂ} (X : x≠0) (Y : y≠0) :
    uniformU g x-uniformU g y=(g:ℂ)*(x-y)*(1-x⁻¹*y⁻¹) := by
  unfold uniformU
  field_simp [X,Y] <;> ring

theorem no_unit_product {x y : ℂ} (X : 1<‖x‖) (Y : 1<‖y‖) :
    1-x⁻¹*y⁻¹≠0 := by
  have P : ‖x⁻¹*y⁻¹‖<1 := by
    rw [norm_mul,norm_inv,norm_inv]
    have H := (inv_lt_one₀ (show 0<‖x‖ by linarith)).mpr X
    have J := (inv_lt_one₀ (show 0<‖y‖ by linarith)).mpr Y
    exact (mul_lt_mul_of_pos_right H (by positivity : 0<‖y‖⁻¹)).trans (by simpa using J)
  intro E
  exact P.ne (by rw [←sub_eq_zero.mp E,norm_one])

/-- Direct quantitative continuity without assuming an analytic branch
for the choice of exterior root. -/
theorem xp_lipschitz_at (g u v : ℝ) (G : 0<g) :
    g*(1-‖xp g u‖⁻¹)*‖xp g u-xp g v‖≤|u-v| := by
  obtain ⟨X,A⟩ := xp_spec g u G
  obtain ⟨Y,B⟩ := xp_spec g v G
  have H:=uniform_difference g (xp_ne g u G) (xp_ne g v G)
  rw [A,B,show (u:ℂ)+I/2-((v:ℂ)+I/2)=((u-v:ℝ):ℂ) by push_cast;ring] at H
  have K:=congrArg norm H
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G] at K
  rw [K]
  have P : 1-‖xp g u‖⁻¹≤‖1-(xp g u)⁻¹*(xp g v)⁻¹‖ := by
    have R:=norm_sub_norm_le (1:ℂ) ((xp g u)⁻¹*(xp g v)⁻¹)
    rw [norm_one,norm_mul,norm_inv,norm_inv] at R
    have T:‖xp g u‖⁻¹*‖xp g v‖⁻¹≤‖xp g u‖⁻¹ := by
      have L := (inv_lt_one₀ (show 0<‖xp g v‖ by linarith)).mpr Y
      exact mul_le_of_le_one_right (by positivity) L.le
    linarith
  simpa [mul_left_comm, mul_comm, mul_assoc] using mul_le_mul_of_nonneg_left P (show 0≤g*‖xp g u-xp g v‖ by positivity)

theorem xp_cont (g : ℝ) (G : 0<g) : Continuous (xp g) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply Metric.continuousAt_iff.mpr
  intro ε E
  let C:=g*(1-‖xp g u‖⁻¹)
  have H := (xp_spec g u G).1
  have P : 0<C := mul_pos G (sub_pos.mpr ((inv_lt_one₀ (show 0<‖xp g u‖ by linarith)).mpr H))
  refine ⟨C*ε,mul_pos P E,?_⟩
  intro v V
  rw [Real.dist_eq,dist_eq_norm] at *
  have K := xp_lipschitz_at g u v G
  rw [norm_sub_rev,abs_sub_comm] at K
  exact (lt_of_mul_lt_mul_left (K.trans_lt V) P.le)

theorem xm_cont (g : ℝ) (G : 0<g) : Continuous (xm g) :=
  Complex.continuous_conj.comp (xp_cont g G)

#print axioms xp_spec
#print axioms xm_spec
#print axioms xp_cont
end AdS5CFT4.Perturbative.Hexagon

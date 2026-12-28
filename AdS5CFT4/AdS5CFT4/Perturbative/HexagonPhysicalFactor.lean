import AdS5CFT4.Perturbative.HexagonDHMContinuity

/-! Actual SL(2) two-excitation form factor from Eq.(3) of
arXiv:1505.06745. The dynamical bootstrap ansatz is the physical
input. The exterior Zhukovsky difference identities give the
regular factor and remove the coincident-rapidity zero exactly. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hexagon
open Complex Filter
open QSC.SmallSpin
open scoped ComplexConjugate Topology

def Z (x y : ℂ) := 1-x⁻¹*y⁻¹

theorem Zne {x y : ℂ} (X : 1<‖x‖) (Y : 1<‖y‖) : Z x y≠0:=no_unit_product X Y

def h (g u v : ℝ) :=
  (xm g u-xm g v)/(xm g u-xp g v)*
  Z (xm g u) (xp g v)/Z (xp g u) (xp g v)/(sigma g u v)

def f (g u v : ℝ) := (h g u v)⁻¹

def R (g u v : ℝ) :=
  Z (xm g u) (xm g v)*Z (xp g u) (xp g v)/(Z (xm g u) (xp g v))^2*sigma g u v

theorem Rne (g u v : ℝ) (G : 0<g) : R g u v≠0 := by
  unfold R
  exact mul_ne_zero (div_ne_zero
    (mul_ne_zero (Zne (xm_spec g u G).1 (xm_spec g v G).1)
      (Zne (xp_spec g u G).1 (xp_spec g v G).1))
    (pow_ne_zero _ (Zne (xm_spec g u G).1 (xp_spec g v G).1))) (exp_ne_zero _)

theorem dmm (g u v : ℝ) (G : 0<g) :
    (g:ℂ)*(xm g u-xm g v)*Z (xm g u) (xm g v)=((u-v:ℝ):ℂ) := by
  have H := uniform_difference g (xm_ne g u G) (xm_ne g v G)
  rw [(xm_spec g u G).2,(xm_spec g v G).2] at H
  unfold Z
  rw [←H]
  push_cast
  ring

theorem dmp (g u v : ℝ) (G : 0<g) :
    (g:ℂ)*(xm g u-xp g v)*Z (xm g u) (xp g v)=((u-v:ℝ):ℂ)-I := by
  have H := uniform_difference g (xm_ne g u G) (xp_ne g v G)
  rw [(xm_spec g u G).2,(xp_spec g v G).2] at H
  unfold Z
  rw [←H]
  push_cast
  ring

theorem h_regular (g u v : ℝ) (G : 0<g) :
    h g u v=(((u-v:ℝ):ℂ)/(((u-v:ℝ):ℂ)-I))/(R g u v) := by
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  have D:((u-v:ℝ):ℂ)-I≠0:=by
    intro E
    have H:=congrArg Complex.im E
    simp [Complex.sub_im] at H
  have A:=Zne (xm_spec g u G).1 (xm_spec g v G).1
  have B:=Zne (xm_spec g u G).1 (xp_spec g v G).1
  have C:=Zne (xp_spec g u G).1 (xp_spec g v G).1
  have S:sigma g u v≠0:=exp_ne_zero _
  have T : xm g u-xp g v≠0:=by
    intro E
    have H:=dmp g u v G
    rw [E,mul_zero,zero_mul] at H
    exact D H.symm
  have M:xm g u-xm g v=((u-v:ℝ):ℂ)/((g:ℂ)*Z (xm g u) (xm g v)):=by
    apply (eq_div_iff (mul_ne_zero N A)).mpr
    rw [←dmm g u v G]
    ring
  have J:xm g u-xp g v=(((u-v:ℝ):ℂ)-I)/((g:ℂ)*Z (xm g u) (xp g v)):=by
    apply (eq_div_iff (mul_ne_zero N B)).mpr
    rw [←dmp g u v G]
    ring
  unfold h R
  rw [M,J]
  field_simp [N,A,B,C,S,D] <;> ring

theorem f_regular (g u v : ℝ) (G : 0<g) (N : v≠u) :
    (((v-u:ℝ):ℂ)) * f g u v=(I-((u-v:ℝ):ℂ))*R g u v := by
  have D:((u-v:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr N.symm)
  unfold f
  rw [h_regular g u v G]
  field_simp [D,Rne g u v G] <;> push_cast <;> ring

theorem R_cont (g u : ℝ) (G : 0<g) : Continuous (R g u) := by
  have A:Continuous (fun v=>(xp g v)⁻¹):=(xp_cont g G).inv₀ (fun v=>xp_ne g v G)
  have B:Continuous (fun v=>(xm g v)⁻¹):=(xm_cont g G).inv₀ (fun v=>xm_ne g v G)
  unfold R Z
  exact (((continuous_const.sub (continuous_const.mul B)).mul
    (continuous_const.sub (continuous_const.mul A))).div
    ((continuous_const.sub (continuous_const.mul A)).pow 2)
    (fun v=>pow_ne_zero _ (Zne (xm_spec g u G).1 (xp_spec g v G).1))).mul (sigma_right_cont g u G)

theorem actual_f_residue (g u : ℝ) (G : 0<g) :
    Tendsto (fun v=>((v-u:ℝ):ℂ)*f g u v) (𝓝[≠] u) (𝓝 (I*R g u u)) := by
  have H : Continuous (fun v:ℝ=>(I-((u-v:ℝ):ℂ))*R g u v):=
    (continuous_const.sub (continuous_ofReal.comp (continuous_const.sub continuous_id))).mul (R_cont g u G)
  have T := H.continuousAt (x:=u) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:={u}ᶜ))
  simp only [sub_self,Complex.ofReal_zero,sub_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (f_regular g u v G hv).symm

#print axioms h_regular
#print axioms actual_f_residue
end AdS5CFT4.Perturbative.Hexagon

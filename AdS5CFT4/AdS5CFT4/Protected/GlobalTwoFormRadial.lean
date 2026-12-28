import AdS5CFT4.Protected.GlobalTwoFormExterior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Selected actual massive complex first-order two-form on global
AdS5. Unit common radius; m>0 is the dimensionless magnitude of
the negative IIB mass-operator branch, so *dB=+i m B. The actual
natural ordered round coframe gives dY=−2*3Y. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open Real Complex
open AdS5CFT4.Protected.KK.ThreeForm (Slot)
def aScale(r:ℝ):ℝ:=1/Real.cos r
def bScale(r:ℝ):ℝ:=Real.sin r/Real.cos r
def hp(m:ℕ)(r:ℝ):ℝ:=Real.sin r^2*Real.cos r^m
def hpDer(m:ℕ)(r:ℝ):ℝ:=(2/bScale r-(m:ℝ)*bScale r)*hp m r
def frequency(m:ℕ):ℝ:=(m:ℝ)+2
def coeffF(m:ℕ)(r:ℝ):ℂ:= -I*(hp m r:ℂ)
def coeffG(m:ℕ)(r:ℝ):ℂ:= -(hp m r:ℂ)/(bScale r:ℂ)
def coeffH(m:ℕ)(r:ℝ):ℂ:=hp m r

lemma cos_positive(r:ℝ)(A:0<r)(B:r<π/2):0<Real.cos r:=
 Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],B⟩
lemma sin_positive(r:ℝ)(A:0<r)(B:r<π/2):0<Real.sin r:=
 Real.sin_pos_of_pos_of_lt_pi A (by linarith [Real.pi_pos])
lemma a_positive(r:ℝ)(A:0<r)(B:r<π/2):0<aScale r:=one_div_pos.mpr (cos_positive r A B)
lemma b_positive(r:ℝ)(A:0<r)(B:r<π/2):0<bScale r:=div_pos (sin_positive r A B) (cos_positive r A B)
theorem original_metric_identity(r:ℝ)(A:0<r)(B:r<π/2):
 aScale r^2=1+bScale r^2:=by
 unfold aScale bScale
 field_simp [(cos_positive r A B).ne']
 linear_combination -(Real.sin_sq_add_cos_sq r)

theorem actual_radial_deriv(m:ℕ)(r:ℝ)(M:0<m)(A:0<r)(B:r<π/2):
 HasDerivAt (hp m) (hpDer m r) r:=by
 obtain ⟨j,rfl⟩:∃j,m=j+1:=⟨m-1,by omega⟩
 have D:=((Real.hasDerivAt_sin r).pow 2).mul ((Real.hasDerivAt_cos r).pow (j+1))
 have H:HasDerivAt (hp (j+1)) _ r:=D
 convert H using 1
 unfold hpDer hp bScale
 simp only [Nat.add_one_sub_one,Nat.cast_succ,Pi.pow_apply]
 rw [pow_succ (Real.cos r) j]
 generalize Real.cos r^j=c
 field_simp [(cos_positive r A B).ne',(sin_positive r A B).ne']
 ring

theorem algebraic_mode(a b m h:ℝ)(A:0<a)(B:0<b)(E:a^2=1+b^2):
 let f:ℂ:= -I*(h:ℂ)
 let g:ℂ:= -(h:ℂ)/(b:ℂ)
 let dh:ℂ:=((2/b-m*b)*h:ℝ)
 let w:ℂ:=(m+2:ℝ)
 ∀J:Slot,star a b (three (I*w*g+I*dh) (I*w*h+2*f) (dh+2*g)) J=
   I*(m:ℂ)*two f g h J:=by
 dsimp
 intro J
 rw [actual_star a b A B]
 have X:(a:ℂ)^2=1+(b:ℂ)^2:=by exact_mod_cast E
 have I2:I*I= -1:=Complex.I_mul_I
 unfold two
 split_ifs <;>push_cast <;>field_simp [show (a:ℂ)≠0 by exact_mod_cast A.ne',
   show (b:ℂ)≠0 by exact_mod_cast B.ne'] <;>ring_nf <;>simp [Complex.I_sq,X] <;>ring

theorem global_physical_row(m:ℕ)(r:ℝ)(A:0<r)(B:r<π/2)(J:Slot):
 star (aScale r) (bScale r)
   (three (I*(frequency m:ℂ)*coeffG m r+I*(hpDer m r:ℂ))
   (I*(frequency m:ℂ)*coeffH m r+2*coeffF m r)
   ((hpDer m r:ℂ)+2*coeffG m r)) J=
   I*(m:ℂ)*two (coeffF m r) (coeffG m r) (coeffH m r) J:=by
 simpa [frequency,coeffF,coeffG,coeffH,hpDer] using
  algebraic_mode (aScale r) (bScale r) (m:ℝ) (hp m r) (a_positive r A B)
    (b_positive r A B) (original_metric_identity r A B) J

#print axioms actual_radial_deriv
#print axioms global_physical_row
end AdS5CFT4.Protected.GlobalTwoForm

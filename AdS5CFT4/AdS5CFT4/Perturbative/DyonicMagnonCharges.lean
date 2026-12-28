import AdS5CFT4.Perturbative.DyonicMagnonGeometry
import AdS5CFT4.Perturbative.GiantMagnonCharge

/-! # Fixed arbitrary internal spin and its actual conserved-string energy

Integrate two independent target rotation currents on the same regulated
worldsheet as the target-time charge. Both cutoffs can be removed without
subtracting two divergent limits. Conversely arbitrary real target J₂
at positive tension is realized by an explicit boost and two frequencies.
A classical continuous charge is not yet a quantum bound-state pole. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Dyonic
open Real Penrose CircularString Filter
open scoped Interval Topology
set_option linter.unusedSimpArgs false

def J (i j : Fin 4) (k : Motion) (T t l h : ℝ) :=
  T*(∫x in l..h,wedge i j (point k t x) (vel k 1 (vt k) (ut k) t x))
def window (k : Motion) (t l h : ℝ) := (w (U k t h)-w (U k t l))/us k
def J₂ (k : Motion) (T : ℝ) :=2*T*k.s^2*k.q/k.r
def gap (k : Motion) (T : ℝ):=2*T*k.s^2*k.gamma/k.r

theorem kernel_integral (k : Motion) (t l r : ℝ) :
    (∫x in l..r,h (U k t x)^2)=window k t l r:=by
  have S : 0<us k:=mul_pos k.rp k.gp
  have cts : Continuous (fun x=>h (U k t x)^2):=(sech_cont.comp (show Continuous (fun x=>U k t x) by unfold U;fun_prop)).pow 2
  have I (x : ℝ) : HasDerivAt (fun σ=>w (U k t σ)/us k) (h (U k t x)^2) x:=by
    apply (((w_jet _).comp x (velocity_jets k t x).2.1).div_const (us k)).congr_deriv;field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>I x) (cts.intervalIntegrable l r),window];ring

theorem regulated (k : Motion) (T t l r : ℝ) :
    energy T t l r-J 0 1 k T t l r=T*width k*window k t l r ∧
    J 2 3 k T t l r=T*k.s^2*vt k*window k t l r:=by
  have cts : Continuous (fun x=>width k*h (U k t x)^2):=
    continuous_const.mul ((sech_cont.comp (show Continuous (fun x=>U k t x) by unfold U;fun_prop)).pow 2)
  simp only [energy,J,(densities 1 0 0 t 0).1,(fun x=>(metric_spin k t x).2.2.2.2.1),(fun x=>(metric_spin k t x).2.2.2.2.2)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (cts.intervalIntegrable l r)]
  simp only [intervalIntegral.integral_const_mul,kernel_integral];constructor <;>ring

theorem uends (k : Motion) (t : ℝ) : Tendsto (U k t) atTop atTop ∧ Tendsto (U k t) atBot atBot:=by
  have S : 0<us k:=mul_pos k.rp k.gp
  exact ⟨tendsto_atTop_add_const_left atTop _ (tendsto_id.const_mul_atTop S),
    tendsto_atBot_add_const_left atBot _ (tendsto_id.const_mul_atBot S)⟩

theorem actual_charges (k : Motion) (T t : ℝ) :
    Tendsto (fun R=>energy T t (-R) R-J 0 1 k T t (-R) R) atTop (𝓝 (gap k T)) ∧
    Tendsto (fun R=>J 2 3 k T t (-R) R) atTop (𝓝 (J₂ k T)):=by
  obtain ⟨N,M⟩:=uends k t
  have E:=((far.1.comp N).sub ((far.2.1.comp M).comp (tendsto_neg_atTop_atBot (G:=ℝ)))).div_const (us k)
  have W : Tendsto (fun R=>window k t (-R) R) atTop (𝓝 (2/us k)):=by
    rw [show (1:ℝ)- -1=2 by norm_num] at E
    simpa only [window,Function.comp_apply] using E
  have H:=W.const_mul (T*width k)
  have F:=W.const_mul (T*k.s^2*vt k)
  have G : T*width k*(2/us k)=gap k T:=by unfold width us gap;field_simp [k.rp.ne',k.gp.ne'] <;>ring
  have K : T*k.s^2*vt k*(2/us k)=J₂ k T:=by unfold vt us J₂;field_simp [k.rp.ne',k.gp.ne'] <;>ring
  rw [G] at H;rw [K] at F
  simp_rw [(fun R=>(regulated k T t (-R) R).1),(fun R=>(regulated k T t (-R) R).2)]
  exact ⟨H,F⟩

theorem mass_shell (k : Motion) (T : ℝ) : gap k T^2-J₂ k T^2=(2*T*k.s)^2:=by
  have Z : k.s^2*k.boost^2=k.r^2*k.c^2:=by rw [←mul_pow,←mul_pow,k.moving]
  have E : k.s^2*(k.gamma^2-k.q^2)=k.r^2:=by
    linear_combination k.s^2*k.lorentz+Z-k.s^2*k.internal+k.r^2*k.angle
  unfold gap J₂;field_simp [k.rp.ne'];linear_combination T^2*k.s^2*E

theorem fixed_internal_spin {p T : ℝ} (P : 0<p) (Q : p<2*π) (T0 : 0<T) (j t : ℝ) :
    let k:=actual P Q (j/(2*T*sin (p/2)^2));
    Tendsto (fun R=>J 2 3 k T t (-R) R) atTop (𝓝 j) ∧
    Tendsto (fun R=>energy T t (-R) R-J 0 1 k T t (-R) R) atTop
      (𝓝 (sqrt (j^2+(2*T*sin (p/2))^2))) :=by
  let k:=actual P Q (j/(2*T*sin (p/2)^2))
  change Tendsto (fun R=>J 2 3 k T t (-R) R) atTop (𝓝 j) ∧ _
  have S:=sin_pos_of_pos_of_lt_pi (show 0<p/2 by linarith) (by linarith)
  have H : J₂ k T=j:=by
    change 2*T*sin (p/2)^2*(j/(2*T*sin (p/2)^2)*k.r)/k.r=j
    field_simp [k.rp.ne',T0.ne',S.ne']
  have F:=mass_shell k T;rw [H] at F
  have V : 0<gap k T:=by unfold gap;exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) T0) (sq_pos_of_pos k.sp)) k.gp) k.rp
  have E : sqrt (j^2+(2*T*sin (p/2))^2)=gap k T:=by
    apply (sqrt_eq_iff_eq_sq (by positivity) V.le).2
    change gap k T^2-j^2=(2*T*sin (p/2))^2 at F;linarith
  obtain ⟨G,J⟩:=actual_charges k T t
  rw [E];exact ⟨H ▸ J,G⟩
end AdS5CFT4.Perturbative.GiantMagnon.Dyonic
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Dyonic.fixed_internal_spin

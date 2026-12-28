import AdS5CFT4.Perturbative.SphereFixedAngleBeta

/-! Exact reflection of the physical real-axis Virasoro–Shapiro factor.
At s>0, t=−αs,u=−βs (dimensionless s=α' S/4), the meromorphic
Gamma quotient can be written in terms of a positive Beta integral
and the **actual oscillatory sine factors**, not just its exponential
envelope. Thus the excluded string poles/zeros are explicit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FixedAngle
open Real Set Filter
open scoped Topology

def physicalAmplitude (α β s:ℝ):ℝ:=
  AdS5CFT4.Localization.VirasoroEuler.amplitude s (-(α*s)) (-(β*s)) / (s*(α*s)*(β*s))

def oscillation (α β s:ℝ):ℝ:=
  sin (π*(α*s))*sin (π*(β*s))/(π*s^2*sin (π*s))

def safeAngles (α β s d:ℝ):Prop:=
  d≤|sin (π*s)| ∧ d≤|sin (π*(α*s))| ∧ d≤|sin (π*(β*s))|

theorem Gamma_reflect {x:ℝ}(hx:0<x)(hs:sin (π*x)≠0):
    Gamma (1-x)=π/(Gamma x*sin (π*x)):=by
  have g:(Gamma x)≠0:=(Gamma_pos_of_pos hx).ne'
  have H:Gamma x*Gamma (1-x)*sin (π*x)=π:=(eq_div_iff hs).1 (Real.Gamma_mul_Gamma_one_sub x)
  apply (eq_div_iff (mul_ne_zero g hs)).2
  calc
    _=Gamma x*Gamma (1-x)*sin (π*x):=by ring
    _=π:=H

theorem reflected_amplitude {α β s:ℝ}(ha:0<α)(hb:0<β)(hab:α+β=1)(hs:0<s)
    (A:sin (π*s)≠0)(B:sin (π*(α*s))≠0)(C:sin (π*(β*s))≠0):
    physicalAmplitude α β s=(betaMass α β s)^2*oscillation α β s:=by
  have bs:0<α*s:=mul_pos ha hs
  have cs:0<β*s:=mul_pos hb hs
  have gs:(Gamma s)≠0:=(Gamma_pos_of_pos hs).ne'
  have gb:(Gamma (α*s))≠0:=(Gamma_pos_of_pos bs).ne'
  have gc:(Gamma (β*s))≠0:=(Gamma_pos_of_pos cs).ne'
  have H:α*s+β*s=s:=by nlinarith [congrArg (fun x:ℝ=>x*s) hab]
  unfold physicalAmplitude AdS5CFT4.Localization.VirasoroEuler.amplitude oscillation
  rw [sub_neg_eq_add,sub_neg_eq_add,←sub_eq_add_neg,←sub_eq_add_neg,
    add_comm 1 (α*s),add_comm 1 (β*s),add_comm 1 s,
    Real.Gamma_add_one bs.ne',Real.Gamma_add_one cs.ne',Real.Gamma_add_one hs.ne',
    Gamma_reflect hs A,Gamma_reflect bs B,Gamma_reflect cs C,mass_exact ha hb hs,H]
  field_simp [ha.ne',hb.ne',hs.ne',gs,gb,gc,A,B,C,Real.pi_ne_zero]
  <;>ring

theorem safe_sine_nonzero {α β s d:ℝ}(hd:0<d)(h:safeAngles α β s d):
    sin (π*s)≠0∧sin (π*(α*s))≠0∧sin (π*(β*s))≠0:=
  ⟨abs_pos.mp (hd.trans_le h.1),abs_pos.mp (hd.trans_le h.2.1),abs_pos.mp (hd.trans_le h.2.2)⟩

theorem physical_nonzero {α β s d:ℝ}(ha:0<α)(hb:0<β)(hab:α+β=1)(hs:0<s)(hd:0<d)(h:safeAngles α β s d):
    physicalAmplitude α β s≠0:=by
  rcases safe_sine_nonzero hd h with ⟨A,B,C⟩
  rw [reflected_amplitude ha hb hab hs A B C,oscillation]
  exact mul_ne_zero (pow_ne_zero _ (betaMass_pos ha hb hs).ne')
    (div_ne_zero (mul_ne_zero B C) (mul_ne_zero (mul_ne_zero pi_ne_zero (pow_ne_zero _ hs.ne')) A))

theorem exact_amplitude_log {α β s:ℝ}(ha:0<α)(hb:0<β)(hab:α+β=1)(hs:0<s)
    (A:sin (π*s)≠0)(B:sin (π*(α*s))≠0)(C:sin (π*(β*s))≠0):
    log |physicalAmplitude α β s| =
      2*log (betaMass α β s)+
      (log |sin (π*(α*s))|+log |sin (π*(β*s))|-log |sin (π*s)|)-
      log π-2*log s:=by
  rw [reflected_amplitude ha hb hab hs A B C,oscillation,abs_mul,abs_div,abs_mul,abs_mul,abs_mul,
    abs_of_pos (sq_pos_of_pos (betaMass_pos ha hb hs)),abs_of_pos pi_pos,abs_of_pos (sq_pos_of_pos hs)]
  have a:=abs_pos.mpr A
  have b:=abs_pos.mpr B
  have c:=abs_pos.mpr C
  rw [log_mul (sq_pos_of_pos (betaMass_pos ha hb hs)).ne'
    (div_pos (mul_pos b c) (mul_pos (mul_pos pi_pos (sq_pos_of_pos hs)) a)).ne',
    log_div (mul_pos b c).ne' (mul_pos (mul_pos pi_pos (sq_pos_of_pos hs)) a).ne',
    log_mul b.ne' c.ne',log_mul (mul_pos pi_pos (sq_pos_of_pos hs)).ne' a.ne',
    log_mul pi_ne_zero (sq_pos_of_pos hs).ne',log_pow,log_pow]
  ring

#print axioms reflected_amplitude
#print axioms physical_nonzero
#print axioms exact_amplitude_log
end AdS5CFT4.Perturbative.FixedAngle

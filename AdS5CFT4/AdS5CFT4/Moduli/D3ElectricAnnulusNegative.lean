import AdS5CFT4.Moduli.D3ElectricAnnulusAction
/-! True scaling negative direction of the selected annulus.
A direct second variation of the actual area and signed electric
boundary terms. This does not determine the complete Morse index. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS5CFT4.Moduli.ElectricAnnulus
def scaleRoot(s p:ℝ):ℝ:=sqrt (1+(s*p)^2)
lemma scale_root_pos(s p:ℝ):0<scaleRoot s p:=by unfold scaleRoot;positivity
lemma scale_root_sq(s p:ℝ):scaleRoot s p^2=1+(s*p)^2:=Real.sq_sqrt (by positivity)
def scaleDensity(s ρ p:ℝ):ℝ:=areaDensity (s*ρ) (s*p)
def scaleFirst(s ρ p:ℝ):ℝ:=ρ*scaleRoot s p+ρ*s^2*p^2/scaleRoot s p
def scaleSecond(s ρ p:ℝ):ℝ:=3*ρ*s*p^2/scaleRoot s p-ρ*s^3*p^4/scaleRoot s p^3
lemma root_jet(s p:ℝ):HasDerivAt (fun t=>scaleRoot t p) (s*p^2/scaleRoot s p) s:=by
 have B:HasDerivAt (fun t:ℝ=>t*p) p s:=by simpa using (hasDerivAt_id s).mul_const p
 have C:=(Real.hasDerivAt_sqrt (by positivity:1+(s*p)^2≠0)).scomp s ((B.fun_pow 2).const_add 1)
 apply C.congr_deriv
 unfold scaleRoot
 simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,smul_eq_mul]
 field_simp [(sqrt_pos.mpr (by positivity:0<1+(s*p)^2)).ne']
 <;>ring
theorem scale_first_jet(s ρ p:ℝ):HasDerivAt (fun x=>scaleDensity x ρ p) (scaleFirst s ρ p) s:=by
 have A:HasDerivAt (fun x:ℝ=>x*ρ) ρ s:=by simpa using (hasDerivAt_id s).mul_const ρ
 apply (A.fun_mul (root_jet s p)).congr_deriv
 unfold scaleFirst
 ring
theorem scale_second_jet(s ρ p:ℝ):HasDerivAt (fun x=>scaleFirst x ρ p) (scaleSecond s ρ p) s:=by
 have A:HasDerivAt (fun x:ℝ=>ρ*x^2*p^2) (ρ*(2*s)*p^2) s:=by
  convert (((hasDerivAt_id s).fun_pow 2).const_mul ρ).mul_const (p^2) using 1 <;>simp
 have C:=root_jet s p
 apply ((C.const_mul ρ).add (A.div C (scale_root_pos s p).ne')).congr_deriv
 unfold scaleSecond
 field_simp [(scale_root_pos s p).ne']
 <;>ring
lemma scale_gap(ρ p:ℝ):scaleSecond 1 ρ p-scaleFirst 1 ρ p= -ρ/scaleRoot 1 p^3:=by
 unfold scaleSecond scaleFirst
 have R:=scale_root_sq 1 p
 simp only [one_mul] at R
 field_simp [(scale_root_pos 1 p).ne']
 linear_combination (-ρ*scaleRoot 1 p^2+ρ*p^2-ρ)*R
theorem scaleDensity_cont(ρ p:ℝ→ℝ)(hρ:Continuous ρ)(hp:Continuous p):
 Continuous (fun z:ℝ×ℝ=>scaleDensity z.1 (ρ z.2) (p z.2)):=by
 unfold scaleDensity areaDensity;fun_prop
theorem scaleFirst_cont(ρ p:ℝ→ℝ)(hρ:Continuous ρ)(hp:Continuous p):
 Continuous (fun z:ℝ×ℝ=>scaleFirst z.1 (ρ z.2) (p z.2)):=by
 have C:Continuous (fun z:ℝ×ℝ=>scaleRoot z.1 (p z.2)):=by unfold scaleRoot;fun_prop
 have N:∀z:ℝ×ℝ,scaleRoot z.1 (p z.2)≠0:=fun z=>(scale_root_pos _ _).ne'
 unfold scaleFirst
 fun_prop (disch:=assumption)
theorem scaleSecond_cont(ρ p:ℝ→ℝ)(hρ:Continuous ρ)(hp:Continuous p):
 Continuous (fun z:ℝ×ℝ=>scaleSecond z.1 (ρ z.2) (p z.2)):=by
 let R(z:ℝ×ℝ):ℝ:=scaleRoot z.1 (p z.2)
 have C:Continuous R:=by unfold R scaleRoot;fun_prop
 have N:∀z,R z≠0:=fun z=>(scale_root_pos _ _).ne'
 have N3:∀z,R z^3≠0:=fun z=>pow_ne_zero _ (N z)
 change Continuous (fun z:ℝ×ℝ=>3*ρ z.2*z.1*(p z.2)^2/R z-ρ z.2*z.1^3*(p z.2)^4/R z^3)
 have U:Continuous (fun z:ℝ×ℝ=>3*ρ z.2*z.1*(p z.2)^2):=by fun_prop
 have V:Continuous (fun z:ℝ×ℝ=>ρ z.2*z.1^3*(p z.2)^4):=by fun_prop
 exact (U.div C N).sub (V.div (C.pow 3) N3)
def scaledAction(T d E0 E1:ℝ)(ρ p:ℝ→ℝ)(s:ℝ):ℝ:=
 action T d E0 E1 (fun y=>s*ρ y) (fun y=>s*p y)
def scaledFirst(T d E0 E1:ℝ)(ρ p:ℝ→ℝ)(s:ℝ):ℝ:=
  2*π*T*(∫y in 0..d,scaleFirst s (ρ y) (p y))+2*π*E0*s*(ρ 0)^2-2*π*E1*s*(ρ d)^2
def scaledSecond(T d E0 E1:ℝ)(ρ p:ℝ→ℝ)(s:ℝ):ℝ:=
  2*π*T*(∫y in 0..d,scaleSecond s (ρ y) (p y))+2*π*E0*(ρ 0)^2-2*π*E1*(ρ d)^2
theorem scaled_first_jet(T d E0 E1 s:ℝ)(hd:0≤d)(ρ p:ℝ→ℝ)(hρ:Continuous ρ)(hp:Continuous p):
 HasDerivAt (scaledAction T d E0 E1 ρ p) (scaledFirst T d E0 E1 ρ p s) s:=by
 have J:=compact_integral_jet (fun x y=>scaleDensity x (ρ y) (p y))
  (fun x y=>scaleFirst x (ρ y) (p y)) (scaleDensity_cont ρ p hρ hp) (scaleFirst_cont ρ p hρ hp)
  (fun x y=>scale_first_jet x (ρ y) (p y)) hd (x:=s)
 have A(y:ℝ):HasDerivAt (fun x:ℝ=>x*ρ y) (ρ y) s:=by simpa using (hasDerivAt_id s).mul_const (ρ y)
 apply (((J.const_mul (2*π*T)).add (((A 0).fun_pow 2).const_mul (π*E0))).sub
   (((A d).fun_pow 2).const_mul (π*E1))).congr_deriv
 unfold scaledFirst
 simp;ring
theorem scaled_second_jet(T d E0 E1 s:ℝ)(hd:0≤d)(ρ p:ℝ→ℝ)(hρ:Continuous ρ)(hp:Continuous p):
 HasDerivAt (scaledFirst T d E0 E1 ρ p) (scaledSecond T d E0 E1 ρ p s) s:=by
 have J:=compact_integral_jet (fun x y=>scaleFirst x (ρ y) (p y))
  (fun x y=>scaleSecond x (ρ y) (p y)) (scaleFirst_cont ρ p hρ hp) (scaleSecond_cont ρ p hρ hp)
  (fun x y=>scale_second_jet x (ρ y) (p y)) hd (x:=s)
 have A(E y:ℝ):HasDerivAt (fun x:ℝ=>2*π*E*x*(ρ y)^2) (2*π*E*(ρ y)^2) s:=by
  convert ((hasDerivAt_id s).const_mul (2*π*E)).mul_const ((ρ y)^2) using 1 <;>simp
 exact ((J.const_mul (2*π*T)).add (A E0 0)).sub (A E1 d)
theorem actual_scale_stationary{d b0 b1 T:ℝ}(hd:0<d)(b0l:-1<b0)(b1u:b1<1)(h:b0<b1):
 scaledFirst T d (T*b0) (T*b1) (radius (neck d b0 b1) (artanh b0))
   (slope (neck d b0 b1) (artanh b0)) 1=0:=by
 let ρ:=radius (neck d b0 b1) (artanh b0)
 let p:=slope (neck d b0 b1) (artanh b0)
 have hρ:Continuous ρ:=by unfold ρ radius tilt;fun_prop
 have hp:Continuous p:=by unfold p slope tilt;fun_prop
 have J:=actual_stationary_annulus (T:=T) hd b0l b1u h ρ p hρ hp
   (fun y=>radius_jet (neck_pos hd b0l b1u h) _ y)
 have L:=scaled_first_jet T d (T*b0) (T*b1) 1 hd.le ρ p hρ hp
 have K:HasDerivAt (fun e=>scaledAction T d (T*b0) (T*b1) ρ p (1+e))
    (scaledFirst T d (T*b0) (T*b1) ρ p 1) 0:=by
  have A:HasDerivAt (fun e:ℝ=>1+e) 1 0:=(hasDerivAt_id (0:ℝ)).const_add 1
  have L':HasDerivAt (scaledAction T d (T*b0) (T*b1) ρ p) (scaledFirst T d (T*b0) (T*b1) ρ p 1) (1+0):=by simpa using L
  apply (L'.comp 0 A).congr_deriv
  ring
 have E:(fun e=>scaledAction T d (T*b0) (T*b1) ρ p (1+e))=
   (fun e=>action T d (T*b0) (T*b1) (fun y=>ρ y+e*ρ y) (fun y=>p y+e*p y)):=by
  funext e
  unfold scaledAction
  congr 1 <;>funext y <;>ring
 rw [E] at K
 exact K.unique J
#print axioms scaled_second_jet
#print axioms actual_scale_stationary
end AdS5CFT4.Moduli.ElectricAnnulus

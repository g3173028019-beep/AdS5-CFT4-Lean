import AdS5CFT4.Protected.NormalizedWittenThree
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Genuine extremal pole of the positive AdS₅ contact measure
Regulate by adding p>0 to the two short dimensions r and q, leaving
the long dimension q+r fixed. Every positive-p integral is the original,
absolutely integrable bulk integral. Its residue is computed one-sided
at p=0. This alone is not a prescription for the extremal CPO action. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real MeasureTheory Filter Set Witten Witten.Contact
open scoped Topology
def density (p q r:ℝ) (x y w:E4) (Z:Point 4):ℝ:=
 Z.1^(-(5:ℝ))*Kraw (p+r) Z.1 Z.2 x*Kraw (p+q) Z.1 Z.2 y*Kraw (q+r) Z.1 Z.2 w
def data {p q r:ℝ} (hp:0<p) (hq:2≤q) (hr:2≤r):Data 4:=
 ⟨p,q,r,hp,by linarith,by linarith,by norm_num;linarith⟩
lemma as_full {p q r:ℝ} (hp:0<p) (hq:2≤q) (hr:2≤r) (x y w:E4):
 density p q r x y w=fullDensity (data hp hq hr) x y w:=by
 funext Z;norm_num [density,fullDensity,data,Data.a,Data.b,Data.c]
theorem actual {p q r:ℝ} (hp:0<p) (hq:2≤q) (hr:2≤r)
 {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):Integrable (density p q r x y w) (halfSpace 4):=by
 rw [as_full hp hq hr];exact full_integrable (data hp hq hr) hxy hyw hxw
def residue (q r:ℝ) (x y w:E4):ℝ:=
 π^2/2*Gamma (q+r-2)/Gamma (q+r)*(dist y w)^(-2*q)*(dist x w)^(-2*r)
def extended (p q r:ℝ) (x y w:E4):ℝ:=π^2/2*
 (Gamma (p+q+r-2)*Gamma (p+1)*Gamma q*Gamma r)/(Gamma (p+r)*Gamma (p+q)*Gamma (q+r))*
 (dist x y)^(-2*p)*(dist y w)^(-2*q)*(dist x w)^(-2*r)
theorem mass_identity {p q r:ℝ} (hp:0<p) (hq:2≤q) (hr:2≤r)
 {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 p*(∫Z,density p q r x y w Z ∂halfSpace 4)=extended p q r x y w:=by
 rw [as_full hp hq hr];change p*fullIntegral (data hp hq hr) x y w=_
 rw [contact_three _ hxy hyw hxw,contactCoefficient,extended,Gamma_add_one hp.ne']
 simp only [data,Data.u,Data.a,Data.b,Data.c]
 norm_num;ring
theorem continuous_gamma {t:ℝ} (ht:0<t):ContinuousAt Gamma t:=
 (Real.differentiableAt_Gamma (fun n=>by have h:(0:ℝ)≤n:=Nat.cast_nonneg n;linarith)).continuousAt
theorem continuous_extended {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4} (hxy:x≠y):
 ContinuousAt (fun p=>extended p q r x y w) 0:=by
 have Ga (f:ℝ→ℝ) (hf:ContinuousAt f 0) (h:0<f 0):ContinuousAt (fun p=>Gamma (f p)) 0:=
   (continuous_gamma h).comp hf
 have ga:=Ga (fun p=>p+q+r-2) (by fun_prop) (by linarith)
 have gb:=Ga (fun p=>p+1) (by fun_prop) (by norm_num)
 have gc:=Ga (fun p=>p+r) (by fun_prop) (by linarith)
 have gd:=Ga (fun p=>p+q) (by fun_prop) (by linarith)
 have den:Gamma (0+r)*Gamma (0+q)*Gamma (q+r)≠0:=by
   exact mul_ne_zero (mul_ne_zero (Gamma_pos_of_pos (by linarith)).ne' (Gamma_pos_of_pos (by linarith)).ne') (Gamma_pos_of_pos (by linarith)).ne'
 have pw:ContinuousAt (fun p:ℝ=>(dist x y)^(-2*p)) 0:=
   (continuousAt_const_rpow (a:=dist x y) (dist_pos.mpr hxy).ne').comp (by fun_prop)
 unfold extended
 have top:= (continuousAt_const (y:=π^2/2)).mul (((ga.mul gb).mul (continuousAt_const (y:=Gamma q))).mul (continuousAt_const (y:=Gamma r)))
 have bot:=(gc.mul gd).mul (continuousAt_const (y:=Gamma (q+r)))
 exact (((top.div bot den).mul pw).mul continuousAt_const).mul continuousAt_const
theorem extended_zero {q r:ℝ} (hq:2≤q) (hr:2≤r) (x y w:E4):
 extended 0 q r x y w=residue q r x y w:=by
 simp [extended,residue]
 field_simp [(Gamma_pos_of_pos (show 0<q by linarith)).ne',(Gamma_pos_of_pos (show 0<r by linarith)).ne'] <;> ring <;> simp
theorem mass_residue {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 Tendsto (fun p=>p*(∫Z,density p q r x y w Z ∂halfSpace 4)) (𝓝[>] 0) (𝓝 (residue q r x y w)):=by
 have e:= (continuous_extended (w:=w) hq hr hxy).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 rw [extended_zero hq hr] at e
 apply e.congr'
 filter_upwards [self_mem_nhdsWithin] with p hp using (mass_identity hp hq hr hxy hyw hxw).symm
theorem residue_pos {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4} (hyw:y≠w) (hxw:x≠w):
 0<residue q r x y w:=by
 unfold residue
 have g:=Gamma_pos_of_pos (show 0<q+r-2 by linarith)
 have gm:=Gamma_pos_of_pos (show 0<q+r by linarith)
 have hy:=rpow_pos_of_pos (dist_pos.mpr hyw) (-2*q)
 have hx:=rpow_pos_of_pos (dist_pos.mpr hxw) (-2*r)
 positivity
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.mass_residue

import AdS5CFT4.Protected.TauKKQuarticCanonical
import AdS5CFT4.Protected.GlobalQuarticEnergy
/-! Actual normalized global AdS5 mode and its Lorentzian kinetic
readout for the charged complex KK scalar. Unlike the previous
real BF quartic, the particle mode has the original complex
positive-frequency derivative and its conjugate. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
open Complex Real Finset AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Protected.Tau
open AdS5CFT4.Protected.Tau.Disk
open AdS5CFT4.Protected.GlobalQuartic (normalizedMode normFactor literal_ground_power)
open scoped Classical

lemma actual_radial_ground_deriv{L Δ x:ℝ}(hΔ:2≤Δ)(hx:x<1):
 deriv (normalizedMode L Δ) x= -(Δ/2)*normalizedMode L Δ x/(1-x):=by
 have Q:0<1-x:=sub_pos.mpr hx
 have E:normalizedMode L Δ=(fun t=>sqrt (normFactor L Δ)*(1-t)^(Δ/2)):=by
  funext t;unfold normalizedMode;rw [literal_ground_power hΔ]
 rw [E]
 have H:=(((Real.hasDerivAt_rpow_const (p:=Δ/2) (Or.inl Q.ne')).comp x
    ((hasDerivAt_id x).const_sub 1))).const_mul (sqrt (normFactor L Δ))
 have H':deriv (fun t=>sqrt (normFactor L Δ)*(1-t)^(Δ/2)) x=
   sqrt (normFactor L Δ)*(Δ/2*(1-x)^(Δ/2-1)*(-1)):=by simpa only [Function.comp_def] using H.deriv
 rw [H',rpow_sub Q,rpow_one]
 ring

def modeJet(L Δ x:ℝ):Fin 5→ℂ:=
 ![-Complex.I*(Δ:ℂ)*(normalizedMode L Δ x:ℂ),((deriv (normalizedMode L Δ) x:ℝ):ℂ),0,0,0]

theorem actual_global_kinetic{L Δ x:ℝ}(hL:0<L)(hΔ:2≤Δ)(hx:x<1):
 jetPair (fun i j=>compactInverse L x i j) (modeJet L Δ x)=
 Δ^2/L^2*(2*x-1)*normalizedMode L Δ x^2:=by
 unfold jetPair contract
 norm_num [modeJet,reJet,imJet,compactInverse,Matrix.diagonal_apply,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
 rw [actual_radial_ground_deriv hΔ hx]
 unfold inverseDiag
 simp
 field_simp [hL.ne',(sub_pos.mpr hx).ne']
 ring

#print axioms actual_radial_ground_deriv
#print axioms actual_global_kinetic
end AdS5CFT4.Protected.KK.ThreeForm.TauQuartic

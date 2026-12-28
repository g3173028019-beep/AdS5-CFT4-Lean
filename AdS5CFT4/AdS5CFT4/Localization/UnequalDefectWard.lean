import AdS5CFT4.Localization.UnequalDefectJets
/-! The actual two superconformal Ward directions 2205.09765 (5.6).
In positive s,t chart z=s², α=s², the first direction is proportional to
∂s+s∂α, and the other one follows by exchange. The derivative is taken
before restriction to α=z, not along that restriction. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.UnequalDefect

def ampJet(r d l a b e k c:ℝ):ℝ:=
  f0d r d b e*sig a^2+f0 r d*(2*sig a*sigd a c)+
  (f1d r d b e*sig a+f1 r d*sigd a c)+f2d r l b k

theorem amplitude_jet {r d l a:ℝ→ℝ}{x b e k c:ℝ}
    (R:HasDerivAt r b x)(D:HasDerivAt d e x)(L:HasDerivAt l k x)(A:HasDerivAt a c x)
    (U:1+r x≠0)(H:d x≠0)(J:a x≠0):
    HasDerivAt (fun h ↦ amp (r h) (d h) (l h) (a h))
      (ampJet (r x) (d x) (l x) (a x) b e k c) x := by
  have P:=f0_jet R D U H
  have Q:=f1_jet R D U H
  have V:=f2_jet R L U
  have W:=sig_jet A J
  convert ((P.mul (pow2jet W)).add (Q.mul W)).add V using 1
  · rfl
  · unfold ampJet;ring

/-- The numerator after clearing denominators of the actual directional
derivative vanishes exactly at α=s². -/
theorem ward_algebra {s t:ℝ}(S:s≠0)(T:t≠0)
    (D:(1-s^2)*(1-t^2)≠0)(U:1+s*t≠0):
    ampJet (s*t) ((1-s^2)*(1-t^2)) (s^2+t^2) (s^2)
      t (-2*s*(1-t^2)) (2*s) s=0:=by
  unfold ampJet f0d f1d f2d sigd qjet n0 v0 n0d v0d n11 v11 n11d v11d
    n12 v12 n12d v12d n2 n2d ns nsd f0 f1 sig
  have DS:1-s^2≠0 := (mul_ne_zero_iff.mp D).1
  have DT:1-t^2≠0 := (mul_ne_zero_iff.mp D).2
  field_simp [S,T,DS,DT,U]
  <;> ring

theorem ward_jet {s t:ℝ}(S:s≠0)(T:t≠0)
    (H:(1-s^2)*(1-t^2)≠0)(U:1+s*t≠0):
    HasDerivAt (fun h:ℝ ↦ position (s+h) t (s^2+s*h)) 0 0 := by
  have J:HasDerivAt (fun h:ℝ ↦ h) 1 0:=hasDerivAt_id _
  have SH:HasDerivAt (fun h:ℝ ↦ s+h) 1 0:=J.const_add s
  have R:HasDerivAt (fun h:ℝ ↦ (s+h)*t) t 0:=by simpa using SH.mul_const t
  have D:HasDerivAt (fun h:ℝ ↦ (1-(s+h)^2)*(1-t^2)) (-2*s*(1-t^2)) 0:=by
    convert (((cjet 0 1).sub (pow2jet SH)).mul_const (1-t^2)) using 1 <;> simp <;> ring
  have L:HasDerivAt (fun h:ℝ ↦ (s+h)^2+t^2) (2*s) 0:=by
    convert (pow2jet SH).add (cjet 0 (t^2)) using 1 <;> simp
  have A:HasDerivAt (fun h:ℝ ↦ s^2+s*h) s 0:=by
    simpa only [mul_one] using ((J.const_mul s).const_add (s^2))
  have X:=amplitude_jet R D L A
    (by simpa using U) (by simpa using H) (by simpa using pow_ne_zero 2 S)
  have X':HasDerivAt (fun h ↦ position (s+h) t (s^2+s*h))
      (ampJet (s*t) ((1-s^2)*(1-t^2)) (s^2+t^2) (s^2) t (-2*s*(1-t^2)) (2*s) s) 0:=by
    simpa only [position,add_zero,mul_zero] using X
  rw [ward_algebra S T H U] at X'
  exact X'

theorem ward_bar_jet {s t:ℝ}(S:s≠0)(T:t≠0)
    (D:(1-s^2)*(1-t^2)≠0)(U:1+s*t≠0):
    HasDerivAt (fun h:ℝ ↦position s (t+h) (t^2+t*h)) 0 0:=by
  have H:=ward_jet T S (by rwa [mul_comm]) (by rwa [mul_comm t s])
  simpa only [exchange s] using H

#print axioms ward_jet
#print axioms ward_bar_jet
end AdS5CFT4.Localization.UnequalDefect

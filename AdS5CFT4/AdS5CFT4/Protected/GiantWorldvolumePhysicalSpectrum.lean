import AdS5CFT4.Protected.GiantWorldvolumeCovariantEL

/-! End-to-end connect the actual local Euler currents of the
normalized DBI scalar action to their genuine harmonic/time mode
solutions. The four transverse scalar fields are independent;
for either nonzero coupled frequency the complex polarization is
one-dimensional. The actual real-sphere angular rank is (l+1)^2.
The constant l=0 lower mode is kept separate before fixing J. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Complex
open AdS5CFT4.Moduli.GlobalKG.Angular (V Harmonic SpherePoint angular_multiplicity)
open scoped Classical

lemma mode_diff{l:ℕ}(p:Harmonic l)(w:ℝ)(a:ℂ)(t:ℝ)(x:V):
 DifferentiableAt ℝ (fun r=>harmonicMode p w a r x) t:=
 (((timeWave_deriv w t).const_mul a).mul_const (AdS5CFT4.Moduli.GlobalKG.Angular.evalReal p.val.val x)).differentiableAt
lemma mode_derivative_diff{l:ℕ}(p:Harmonic l)(w:ℝ)(a:ℂ)(t:ℝ)(x:V):
 DifferentiableAt ℝ (deriv (fun r=>harmonicMode p w a r x)) t:=by
 have E:(deriv (fun r=>harmonicMode p w a r x))=fun r=>(Complex.I*(w:ℂ))*harmonicMode p w a r x:=funext fun r=>mode_time_first p w a r x
 rw [E]
 exact (mode_diff p w a t x).const_mul _

theorem actual_transverse_current_spectrum{l:ℕ}(p:Harmonic l)(hp:p≠0)(w:ℝ)(hw:0≤w)(a:ℂ)(ha:a≠0):
 (∀t:ℝ,∀x:SpherePoint,divergence_y (harmonicMode p w a) t x.val=0)↔w=l+1:=by
 simp_rw [genuine_transverse_EL]
 exact physical_transverse_spectrum p hp w hw a ha

lemma paired_current_iff{l:ℕ}(p:Harmonic l)(w:ℝ)(a b:ℂ)(t:ℝ)(x:V):
 divergence_u (harmonicMode p w a) (harmonicMode p w b) t x=0∧divergence_v (harmonicMode p w a) (harmonicMode p w b) t x=0↔
 polarEL (harmonicMode p w a) (harmonicMode p w b) t x=0∧azimuthEL (harmonicMode p w a) (harmonicMode p w b) t x=0:=by
 rw [genuine_polar_EL,genuine_azimuth_EL _ _ _ _ (mode_diff p w a t x) (mode_derivative_diff p w b t x)]

theorem actual_paired_current_spectrum{l:ℕ}(p:Harmonic l)(hp:p≠0)(w:ℝ)(hw:0≤w):
 (∃a b:ℂ,(a≠0∨b≠0)∧∀t:ℝ,∀x:SpherePoint,
    divergence_u (harmonicMode p w a) (harmonicMode p w b) t x.val=0∧
    divergence_v (harmonicMode p w a) (harmonicMode p w b) t x.val=0)↔w=l∨w=l+2:=by
 simp_rw [paired_current_iff]
 exact physical_paired_spectrum p hp w hw

lemma lower_branch_polarization{l:ℕ}(hl:0<l)(a b:ℂ):polarRow l l a b=0↔b= -Complex.I*a:=by
 have H:(l:ℂ)≠0:=by exact_mod_cast hl.ne'
 have E:((angularEigen l-(l:ℝ)^2:ℝ):ℂ)=2*(l:ℂ):=by unfold angularEigen;push_cast;ring
 unfold polarRow
 rw [E]
 constructor
 · intro R
   have K:2*(l:ℂ)*(b+Complex.I*a)=0:=by linear_combination Complex.I*R+2*(l:ℂ)*b*Complex.I_sq
   have Z:(b+Complex.I*a)=0:=(mul_eq_zero.mp K).resolve_left (mul_ne_zero (by norm_num) H)
   linear_combination Z
 · intro h;rw [h];ring_nf;simp [Complex.I_sq] <;>ring

lemma upper_branch_polarization(l:ℕ)(a b:ℂ):polarRow l ((l:ℝ)+2) a b=0↔b=Complex.I*a:=by
 have H:((l:ℂ)+2)≠0:=by exact_mod_cast (show (l:ℝ)+2≠0 by positivity)
 have E:((angularEigen l-((l:ℝ)+2)^2:ℝ):ℂ)= -2*((l:ℂ)+2):=by unfold angularEigen;push_cast;ring
 unfold polarRow
 rw [E]
 push_cast
 constructor
 · intro R
   have K:2*((l:ℂ)+2)*(b-Complex.I*a)=0:=by linear_combination Complex.I*R+2*((l:ℂ)+2)*b*Complex.I_sq
   exact sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_left (mul_ne_zero (by norm_num) H))
 · intro h;rw [h];ring_nf;simp [Complex.I_sq] <;>ring

lemma all_harmonic_multiplicity(l:ℕ):Module.finrank ℂ (Harmonic l)=(l+1)^2:=angular_multiplicity l

#print axioms actual_transverse_current_spectrum
#print axioms actual_paired_current_spectrum
#print axioms lower_branch_polarization
#print axioms upper_branch_polarization
end AdS5CFT4.Protected.GiantFluct

import AdS5CFT4.Protected.NeutralTwistFamilyDerivative
import AdS5CFT4.Protected.TwistTwoFiniteAllSpins
/-! Absolute dimension-dependent family factors from the genuine
Ward collinear blocks. When converting to unit ordinary OPE
amplitudes the R Clebsch and spin-tensor conversion is a fixed
constant κ, independent of the long weight. Its value need not
be guessed to determine the exact coupling derivative ratio.
The law is local to this single mother long multiplet. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist
open Filter
open scoped Topology
open AdS5CFT4.Protected.HighSpin.FiniteOPE
  (harmonic1 harmonic2 finiteRow measuredFinite predictedRatio actual_closed_finite_ratio)

theorem family_relative_ratio{C D f:ℝ→ℝ}{h δ b l d κ:ℝ}
 (F:HasDerivAt f (f h*l) h)(base:HasDerivAt C (C 0*b) 0)
 (target:HasDerivAt D d 0)(D0:D 0≠0)
 (law:(fun a=>D a^2)=ᶠ[𝓝 (0:ℝ)](fun a=>κ*(C a)^2*f (h+δ*a))):
 d/D 0=b+δ*l/2:=by
 have J:HasDerivAt (fun a:ℝ=>h+δ*a) δ 0:=by simpa using (((hasDerivAt_id' (0:ℝ)).const_mul δ).const_add h)
 have V:HasDerivAt (fun a=>f (h+δ*a)) (f h*l*δ) 0:=by
   have F':HasDerivAt f (f h*l) ((fun a:ℝ=>h+δ*a) 0):=by simpa using F
   exact F'.comp (0:ℝ) J
 have E:HasDerivAt (fun a=>κ*(C a)^2*f (h+δ*a))
    (κ*(C 0)^2*f h*(2*b+δ*l)) 0:=by
   convert (((base.pow 2).const_mul κ).mul V) using 1
   simp
   ring
 have Q:HasDerivAt (fun a=>D a^2) (2*D 0*d) 0:=by
   convert target.pow 2 using 1 <;>ring
 have A:=Q.unique (E.congr_of_eventuallyEq law)
 have B:=law.eq_of_nhds
 simp only [mul_zero,add_zero] at B
 rw [←B] at A
 apply (div_eq_iff D0).mpr
 apply mul_left_cancel₀ (mul_ne_zero (by norm_num:(2:ℝ)≠0) D0)
 linear_combination A

/-- Four distinct types of dimension-dependent normalization:
    0 constant (mother singlet, lower 15, or charged 20-prime),
    1 middle singlet, 2 upper singlet, 3 upper 15. -/
def familyFactor(i:Fin 4)(h:ℝ):ℝ:=
 if i=0 then 1 else if i=1 then singletMiddle h else if i=2 then singletTop h else adjointTop h
def familyLog(i:Fin 4)(h:ℝ):ℝ:=
 if i=0 then 0 else if i=1 then middleLog h else if i=2 then topLog h else adjointLog h

theorem family_factor_derivative(i:Fin 4)(h:ℝ)(hh:0<h):
 HasDerivAt (familyFactor i) (familyFactor i h*familyLog i h) h:=by
 fin_cases i
 · change HasDerivAt (familyFactor 0) (familyFactor 0 h*familyLog 0 h) h
   rw [show familyFactor 0=(fun _=>1) by funext x;simp [familyFactor]]
   simpa [familyLog] using log_constant 1 h
 · change HasDerivAt (familyFactor 1) (familyFactor 1 h*familyLog 1 h) h
   rw [show familyFactor 1=singletMiddle by funext x;simp [familyFactor]]
   simpa [familyLog] using actual_middle_derivative h hh
 · change HasDerivAt (familyFactor 2) (familyFactor 2 h*familyLog 2 h) h
   rw [show familyFactor 2=singletTop by funext x;simp [familyFactor]]
   simpa [familyLog] using actual_top_derivative h hh
 · change HasDerivAt (familyFactor 3) (familyFactor 3 h*familyLog 3 h) h
   rw [show familyFactor 3=adjointTop by funext x;simp [familyFactor]]
   simpa [familyLog] using actual_adjoint_top_derivative h hh

/-- In the physical selected 2222 one-loop mother tower,
    j=ell+2=2r+2, h₀=ell+1, and δh/a=2H_j. The measured
    all-spin charged finite source determines b for this same
    multiplet, and the actual family derivative supplies each
    additional ordinary conformal-primary normalization. -/
theorem actual_ordinary_unit_ratio(r:ℕ)(i:Fin 4)(b:ℕ→ℝ)
 (matched:∀m,finiteRow b (2*m)=measuredFinite (2*m))
 {C D:ℝ→ℝ}{d κ:ℝ}
 (base:HasDerivAt C (C 0*b (r+1)) 0)(target:HasDerivAt D d 0)(D0:D 0≠0)
 (law:(fun a=>D a^2)=ᶠ[𝓝 (0:ℝ)]
  (fun a=>κ*(C a)^2*familyFactor i ((2*r+1:ℝ)+2*harmonic1 (2*r+2)*a))):
 d/D 0=predictedRatio (2*r+2)+harmonic1 (2*r+2)*familyLog i (2*r+1):=by
 have H:=family_relative_ratio (family_factor_derivative i (2*(r:ℝ)+1) (by positivity)) base target D0 law
 have E:b (r+1)=predictedRatio (2*r+2):=by
   rw [actual_closed_finite_ratio b matched (r+1)]
   unfold predictedRatio
   rw [show 2*(r+1)=2*r+2 by omega,show 4*(r+1)=2*(2*r+2) by omega]
 rw [E] at H
 ring_nf at H ⊢
 exact H

theorem konishi_mother_ratio:predictedRatio 2+harmonic1 2*familyLog 0 1= -3:=by
 norm_num [predictedRatio,harmonic1,harmonic2,familyLog,Finset.sum_range_succ]

#print axioms family_relative_ratio
#print axioms actual_ordinary_unit_ratio
#print axioms konishi_mother_ratio
end AdS5CFT4.Protected.NeutralTwist

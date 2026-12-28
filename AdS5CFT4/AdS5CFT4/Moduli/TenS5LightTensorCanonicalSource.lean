import AdS5CFT4.Protected.HopfDilatinoAngularProjection
import AdS5CFT4.Moduli.TenS5TensorChiralSource
/-! Canonical omitted light-mode coupling. The physical C2 internal
amplitude is ι_Y Ψ in outward frame, Ψ in ambient *6=+i subspace.
Compute literal unnormalized round S5 Hermitian measure via existing
actual HopfAmbient covariance (valid on all complex 6-vectors).
Ordered alternating component norm factors 1/2! and 1/3! retained.
For tangent radial contraction, ambient norm equals internal norm;
actual_tangent below proves radial annihilation. Sphere radius L
scales inverse 2-form metric as L^-4 and volume L^5; EH zero mode
G5=G10/(π³L^5), standard IIB kinetic −(1/2)|G3|² form norm;
C4 topological term changes mass (verified IIBInternalTopologicalKinetic)
not this kinetic coefficient. Linear sourced light equation in raw Ψ
units: L(□+3/L²)Ψ + 2L³ C_+(F_B,B)=0 (previous ChiralSource,
*_S ι_Y C_+=i C_+|tan). Fixed L and perturbative mixed order only.
This is an omitted field of the selected smaller ansatz, not a new
higher KK tower: Baguet–Hohm–Samtleben 1506.01385 Eq.5.26 retains
this angular shape in the off-diagonal maximal scalar matrix. -/
noncomputable section
namespace AdS5CFT4.Moduli.LightTensorCanonicalSource
open Real Complex Finset MeasureTheory
open AdS5CFT4.Protected.RoundFive
open AdS5CFT4.Protected.HopfAmbient (actual_covariance harmonic_cont)
open scoped BigOperators ComplexConjugate
abbrev Axis:=Fin 6
abbrev Three:=Axis→Axis→Axis→ℂ
def radial(A:Three)(s:S)(j k:Axis):ℂ:=harmonic (fun i=>A i j k) s
def radialInner(A B:Three)(s:S):ℂ:=(1/2:ℂ)*(∑j:Axis,∑k:Axis,conj (radial A s j k)*radial B s j k)
def ambientInner(A B:Three):ℂ:=(∑j:Axis,∑k:Axis,∑i:Axis,conj (A i j k)*B i j k)/6
lemma coord_real(i:Axis)(s:S):conj (real6 s i)=real6 s i:=by fin_cases i <;>simp [real6]
lemma harmonic_conj(v:Six)(s:S):conj (harmonic v s)=harmonic (fun i=>conj (v i)) s:=by
 unfold harmonic scalar;simp only [map_sum,map_mul,coord_real]
lemma actual_mean_entry(A B:Three)(j k:Axis):
 mean (fun s=>conj (radial A s j k)*radial B s j k)=(∑i:Axis,conj (A i j k)*B i j k)/6:=by
 unfold radial;simp_rw [harmonic_conj];exact actual_covariance (fun i=>conj (A i j k)) (fun i=>B i j k)
lemma entry_cont(A B:Three)(j k:Axis):Continuous (fun s=>conj (radial A s j k)*radial B s j k):=
 (Complex.continuous_conj.comp (harmonic_cont (fun i=>A i j k))).mul (harmonic_cont (fun i=>B i j k))
/-- For true alternating Ψ the radial contraction is tangent, so
its ambient Hermitian form norm is the induced unit sphere norm. -/
lemma actual_tangent(A:Three)(ha:∀i j k,A i j k= -A j i k)(s:S)(k:Axis):
 (∑j:Axis,real6 s j*radial A s j k)=0:=by
 unfold radial harmonic scalar
 simp_rw [mul_sum]
 let f(j i:Axis):ℂ:=real6 s j*(A i j k*real6 s i)
 have E:(∑j:Axis,∑i:Axis,f j i)=(∑j:Axis,∑i:Axis,f i j):=sum_comm
 have R:(∑j:Axis,∑i:Axis,f i j)= -(∑j:Axis,∑i:Axis,f j i):=by
   rw [←sum_neg_distrib];apply sum_congr rfl;intro j _;rw [←sum_neg_distrib];apply sum_congr rfl;intro i _
   unfold f;rw [ha j i k];ring
 rw [R] at E
 change (∑j:Axis,∑i:Axis,f j i)=0
 linear_combination E/2
/-- Actual normalized measured sphere complex overlap, general
three-tensors (restrict to alternating/chiral for physical modes). -/
theorem actual_mean_norm(A B:Three):mean (radialInner A B)=ambientInner A B/2:=by
 unfold radialInner ambientInner
 rw [mean_smul]
 have E:mean (fun s=>∑j:Axis,∑k:Axis,conj (radial A s j k)*radial B s j k)=
   ∑j:Axis,∑k:Axis,mean (fun s=>conj (radial A s j k)*radial B s j k):=by
   rw [mean_sum _ _ (fun j _=>continuous_finsetSum _ (fun k _=>entry_cont A B j k))]
   apply sum_congr rfl;intro j _;exact mean_sum _ _ (fun k _=>entry_cont A B j k)
 rw [E];simp_rw [actual_mean_entry,←sum_div];ring
theorem actual_angular_norm(A B:Three):
 (∫s:S,radialInner A B s ∂angular)=((Real.pi:ℂ)^3/2)*ambientInner A B:=by
 have p:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 calc _=(Real.pi:ℂ)^3*mean (radialInner A B):=by unfold mean;field_simp [p]
      _=_:=by rw [actual_mean_norm];ring
/-- Radius-L internal kinetic form divided by the actual EH factor. -/
def kin(L:ℝ)(A B:Three):ℂ:=((L/(Real.pi^3*L^5):ℝ):ℂ)*(∫s:S,radialInner A B s ∂angular)
theorem actual_kin {L:ℝ}(lp:0<L)(A B:Three):kin L A B=ambientInner A B/(2*(L:ℂ)^4):=by
 rw [kin,actual_angular_norm];push_cast
 have l:(L:ℂ)≠0:=by exact_mod_cast lp.ne'
 have p:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 field_simp [l,p] <;>ring
/-- Ψ=√2 L² χ, conventional IIB factor −1/2, canonically
normalized relative to Einstein action in ambient Hermitian metric. -/
theorem actual_canonical_kin {L:ℝ}(lp:0<L)(A B:Three):
 -(1/2:ℂ)*kin L A B*((sqrt (2:ℝ)*L^2:ℝ):ℂ)^2= -ambientInner A B/2:=by
 rw [actual_kin lp]
 have E:(sqrt (2:ℝ)*L^2)^2=2*L^4:=by rw [mul_pow,sq_sqrt (by norm_num)];ring
 have H:((sqrt (2:ℝ)*L^2:ℝ):ℂ)^2=(2:ℂ)*(L:ℂ)^4:=by exact_mod_cast E
 rw [H]
 have l:(L:ℂ)≠0:=by exact_mod_cast lp.ne'
 field_simp [l] <;>ring
/-- Per real chiral component: actual sourced raw residual in Ψ
units, converted to canonical χ=Ψ/(√2 L²). box denotes the true
(□+3/L²)Ψ component, src the mixed C_+ component. -/
theorem actual_canonical_source {L:ℝ}(lp:0<L)(box src:ℝ):
 L*box+2*L^3*src=0↔box/(sqrt (2:ℝ)*L^2)+sqrt (2:ℝ)*src=0:=by
 have A:sqrt (2:ℝ)*L^3*(box/(sqrt (2:ℝ)*L^2))=L*box:=by field_simp [lp.ne',(sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'] <;>ring
 have B:sqrt (2:ℝ)*L^3*(sqrt (2:ℝ)*src)=2*L^3*src:=by
   calc _=(sqrt (2:ℝ))^2*L^3*src:=by ring
        _=_:=by rw [sq_sqrt (by norm_num)]
 have E:L*box+2*L^3*src=sqrt (2:ℝ)*L^3*(box/(sqrt (2:ℝ)*L^2)+sqrt (2:ℝ)*src):=by rw [mul_add,A,B]
 rw [E,mul_eq_zero];exact or_iff_right (ne_of_gt (by positivity))
/-- Physical +√2 Re(χ̄ C_+) interaction derivative on each real
orthonormal chiral component. Standard chiral component basis norm. -/
theorem actual_cubic_variation(χ src:ℝ):HasDerivAt (fun x:ℝ=>sqrt (2:ℝ)*(χ+x)*src) (sqrt (2:ℝ)*src) 0:=by
 simpa only [one_mul,mul_one] using (((hasDerivAt_id' (0:ℝ)).const_add χ).const_mul (sqrt (2:ℝ))).mul_const src
#print axioms actual_tangent
#print axioms actual_angular_norm
#print axioms actual_canonical_kin
#print axioms actual_canonical_source
#print axioms actual_cubic_variation
end AdS5CFT4.Moduli.LightTensorCanonicalSource

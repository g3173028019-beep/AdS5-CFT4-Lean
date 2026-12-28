import AdS5CFT4.Protected.RoundFiveTriple

/-! # LMRS harmonic integrals in the Cartesian SO(6) polarization convention
The null condition is complex bilinear t·t=0, **not** Hermitian zero norm.
The two positive numerical factors below use unnormalized surface volume π³.
For factored symmetric traceless tensors t⊗k the remaining tensor contraction
is literally the indicated product of three dot products. -/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
abbrev Six:=Fin 6→ℂ
def scalar (t u:Six):ℂ:=∑i,t i*u i
def real6 (s:S):Six:=![(s.val 0).re,(s.val 0).im,(s.val 1).re,(s.val 1).im,(s.val 2).re,(s.val 2).im]
def harmonic (t:Six) (s:S):ℂ:=scalar t (real6 s)
def left (t:Six):Flavor:=![(t 0-Complex.I*t 1)/2,(t 2-Complex.I*t 3)/2,(t 4-Complex.I*t 5)/2]
def right (t:Six):Flavor:=![conj ((t 0+Complex.I*t 1)/2),conj ((t 2+Complex.I*t 3)/2),conj ((t 4+Complex.I*t 5)/2)]
lemma represented (t:Six) (s:S):mixedField (left t) (right t) s=harmonic t s:=by
 apply Complex.ext <;>
   simp [mixedField,holField,field,left,right,harmonic,scalar,real6,Fin.sum_univ_succ,
     Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
     Complex.div_re,Complex.div_im,Complex.normSq_ofNat] <;> ring
lemma plane_pair (v u:Six):covariance (left v) (right u)+covariance (left u) (right v)=scalar v u/2:=by
 simp [covariance,left,right,scalar,Fin.sum_univ_succ] 
 ring_nf
 simp only [Complex.I_sq]
 ring
lemma null_cov {v:Six} (h:scalar v v=0):covariance (left v) (right v)=0:=by
 have e:=plane_pair v v;rw [h,zero_div] at e;linear_combination e/2
def sphereTriple (p q r:ℕ):ℝ:=Real.pi^3*magnitude p q r/(2:ℝ)^(p+q+r)
def tensorInvariant (X Y Z:Six) (p q r:ℕ):ℂ:=scalar X Y^p*scalar Y Z^q*scalar X Z^r
/-- All separated or extremal angular tensor factors. Nonextremality is only
needed later for the spacetime integral, not for this compact round volume. -/
theorem all_null (X Y Z:Six) (hx:scalar X X=0) (hy:scalar Y Y=0) (hz:scalar Z Z=0)
 (p q r:ℕ):
 (∫s:S,harmonic X s^(p+r)*harmonic Y s^(p+q)*harmonic Z s^(q+r) ∂angular)=
 (sphereTriple p q r:ℂ)*tensorInvariant X Y Z p q r:=by
 let A:Fin 3→Flavor:=![left X,left Y,left Z]
 let B:Fin 3→Flavor:=![right X,right Y,right Z]
 have nc:∀i,covariance (A i) (B i)=0:=by
   intro i;fin_cases i <;> first | exact null_cov hx | exact null_cov hy | exact null_cov hz
 have e:=three_null A B p q r nc
 change mean (fun s=>mixedField (left X) (right X) s^(p+r)*mixedField (left Y) (right Y) s^(p+q)*
      mixedField (left Z) (right Z) s^(q+r))=(magnitude p q r:ℂ)*
   ((covariance (left X) (right Y)+covariance (left Y) (right X))^p*
    (covariance (left Y) (right Z)+covariance (left Z) (right Y))^q*
    (covariance (left X) (right Z)+covariance (left Z) (right X))^r) at e
 simp_rw [represented,plane_pair] at e
 unfold mean at e
 unfold sphereTriple tensorInvariant
 push_cast
 rw [pow_add,pow_add]
 simp only [div_pow] at e
 have hpi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 field_simp [hpi] at e ⊢
 linear_combination e
def sphereTwo (k:ℕ):ℝ:=2*Real.pi^3/((2:ℝ)^k*((k:ℝ)+1)*(k+2))
theorem norm_from_triple (k:ℕ):sphereTriple k 0 0=sphereTwo k:=by
 unfold sphereTriple sphereTwo magnitude
 simp only [Nat.add_zero,Nat.factorial_zero,Nat.cast_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_one]
 field_simp <;> ring
theorem two_null (X Y:Six) (hx:scalar X X=0) (hy:scalar Y Y=0) (k:ℕ):
 (∫s:S,harmonic X s^k*harmonic Y s^k ∂angular)=(sphereTwo k:ℂ)*scalar X Y^k:=by
 have h:=all_null X Y 0 hx hy (by simp [scalar]) k 0 0
 simpa [norm_from_triple,tensorInvariant] using h
theorem sphere_volume:(∫_:S,(1:ℂ) ∂angular)=(Real.pi:ℂ)^3:=by
 have e:=two_null 0 0 (by simp [scalar]) (by simp [scalar]) 0
 simpa [sphereTwo] using e
end AdS5CFT4.Protected.RoundFive
#print axioms AdS5CFT4.Protected.RoundFive.all_null
#print axioms AdS5CFT4.Protected.RoundFive.two_null

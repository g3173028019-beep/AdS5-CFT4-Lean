import AdS5CFT4.Protected.KonishiSingletMeasured

/-! True separated mixed protected--nonprotected primary cubic.
The short vertex is the full six-flavor singlet K, not a null [0,2,0]
polarization. All three independent matrix Gaussian edges are the
literal weighted Wick integrals already constructed in ThreeEdge*.
This computes the exact tree OPE coefficient, not a nonrenormalization
theorem and not an interacting Konishi structure constant. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiVertex
open MvPolynomial Finset RoundFive OneBridge ThreeEdgeAngular KK.Polarization
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def konishiThree(a b:Six)(F G:Col N):ℂ:=
 ∑i:Axis,physicalThree (flavorBasis i) a b 1 (tTrace N 2) F G
lemma scalar_basis(i:Axis)(b:Six):scalar (flavorBasis i) b=b i:=by
 unfold scalar
 rw [sum_eq_single i]
 · simp [basis_read]
 · intro j hj hne;simp [basis_read,hne]
 · simp

theorem actual_protected_konishi(hN:0<N){p:ℕ}(hp:1≤p)(F G:Col N)(Fh:F.IsHomogeneous p)(Fc:centerDeriv F=0)(a b:Six):
 konishiThree a b F G=2*(p:ℂ)*(scalar a b)^p*Gaussian.inner F G:=by
 unfold konishiThree
 simp_rw [all_three_flavor _ _ _ _ _ _ _ 2 p (homogeneous_tTrace N 2) Fh,
  show 2-1=1 by decide,pow_one,scalar_basis,show ∀i:Axis,scalar a (flavorBasis i)=a i from fun i=>by rw [MixedExchange.scalar_symm,scalar_basis],
  actual_quadratic_color hN F G Fc Fh]
 have E(i:Axis):b i*a i*(scalar a b)^(p-1)*(2*(p:ℂ)*Gaussian.inner F G)=
  (a i*b i)*((scalar a b)^(p-1)*(2*(p:ℂ)*Gaussian.inner F G)):=by ring
 simp_rw [E,←sum_mul]
 change scalar a b*((scalar a b)^(p-1)*(2*(p:ℂ)*Gaussian.inner F G))=_
 rw [←mul_assoc,←pow_succ',show p-1+1=p by omega]
 ring

def konishiNorm(N:ℕ):ℝ:=Real.sqrt (Gaussian.inner (konishi N) (konishi N)).re
def finiteKonishiCurve(N p:ℕ):ℝ:=(p:ℝ)/Real.sqrt (3*((N:ℝ)^2-1))
def unitKonishi(a b:Six)(F G:Col N):ℂ:=konishiThree a b F G/(konishiNorm N:ℂ)

lemma measured_konishi_norm(hN:0<N):
 konishiNorm N=2*Real.sqrt (3*((N:ℝ)^2-1)):=by
 unfold konishiNorm
 rw [actual_konishi_norm hN]
 have E:(12*((N:ℂ)^2-1))=(((4:ℝ)*(3*((N:ℝ)^2-1)):ℝ):ℂ):=by push_cast;ring
 have Q:Real.sqrt (4:ℝ)=2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
 rw [E,Complex.ofReal_re,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),Q]

theorem exact_unit_konishi(hN:2≤N){p:ℕ}(hp:1≤p)(F G:Col N)(Fh:F.IsHomogeneous p)(Fc:centerDeriv F=0)(a b:Six):
 unitKonishi a b F G=(finiteKonishiCurve N p:ℂ)*(scalar a b)^p*Gaussian.inner F G:=by
 rw [unitKonishi,actual_protected_konishi (by omega) hp F G Fh Fc a b,measured_konishi_norm (by omega),finiteKonishiCurve]
 push_cast
 have hn:(2:ℝ)≤N:=by exact_mod_cast hN
 have H:0<Real.sqrt (3*((N:ℝ)^2-1)):=Real.sqrt_pos.2 (by nlinarith)
 have E:(Real.sqrt (3*((N:ℝ)^2-1)):ℂ)≠0:=by exact_mod_cast H.ne'
 field_simp [E]

/-- Unit external source states are arbitrary actual same-charge
color Gram orthonormal states; the separated null wave bilinear
is normalized independently to one. -/
theorem whole_unit_konishi_matrix{ι:Type*}[DecidableEq ι](hN:2≤N){p:ℕ}(hp:1≤p)(state:ι→Col N)
 (hh:∀i,(state i).IsHomogeneous p)(hc:∀i,centerDeriv (state i)=0)
 (hg:∀i j,Gaussian.inner (state i) (state j)=if i=j then 1 else 0)(a b:Six)(hab:scalar a b=1)(i j:ι):
 unitKonishi a b (state i) (state j)=if i=j then (finiteKonishiCurve N p:ℂ) else 0:=by
 rw [exact_unit_konishi hN hp _ _ (hh i) (hc i),hab,one_pow,mul_one,hg]
 split <;>simp

#print axioms actual_protected_konishi
#print axioms exact_unit_konishi
#print axioms whole_unit_konishi_matrix
end AdS5CFT4.Protected.KonishiVertex

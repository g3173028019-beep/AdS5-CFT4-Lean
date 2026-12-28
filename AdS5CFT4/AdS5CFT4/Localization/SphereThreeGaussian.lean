import AdS5CFT4.Localization.SphereComplexGaussian
/-! # Three-source holomorphic realization using four real Gaussian draws
For a single Wilson loop and two mutually separated local
insertions, the two local sources have null self-pairing, but
their separated cross contraction is nonzero. On independent
(U,V) and (W,Z) real Gaussian pairs, take
X=aU, Y=b(iU+V)+(W+iZ), T=d(iU+V)+(q/2)(W-iZ).
Then E[XX]=a², E[XY]=iab, E[XT]=iad, E[YY]=E[TT]=0,
E[YT]=q. The true Gaussian integral gives the whole three-source
complex MGF for any signs and strengths. This does not impose an
indefinite probability measure or pretend contact self-correlations
are the same as a separated local/local kernel.
-/
open Complex MeasureTheory ProbabilityTheory
noncomputable section
namespace AdS5CFT4.Localization.SphereThreeGaussian
open SphereComplexGaussian SphereGaussianPair

abbrev State:=P×P
abbrev measure:Measure State:=μ.prod μ
def x(a:ℝ)(p:State):ℂ:=X a p.1
def y(b:ℝ)(p:State):ℂ:=Y b p.1+(p.2.1:ℂ)+Complex.I*(p.2.2:ℂ)
def z(d q:ℝ)(p:State):ℂ:=Y d p.1+(q:ℂ)/2*((p.2.1:ℂ)-Complex.I*(p.2.2:ℂ))

def E(r s t:ℂ)(a b d q:ℝ):ℂ:=
  (r*(a:ℂ))^2/2+Complex.I*(a:ℂ)*r*((b:ℂ)*s+(d:ℂ)*t)+(q:ℂ)*s*t
def joint(a b d q:ℝ)(r s t:ℂ):ℂ:=
  ∫p:State,Complex.exp (r*x a p+s*y b p+t*z d q p) ∂measure

theorem pair_factor (A B:ℂ):
    (∫p:P,Complex.exp (A*(p.1:ℂ)+B*(p.2:ℂ)) ∂μ)=
      Complex.exp (A^2/2+B^2/2):=by
  simp_rw [Complex.exp_add]
  rw [integral_prod_mul (μ:=stdGaussian) (ν:=stdGaussian)
    (fun u:ℝ ↦Complex.exp (A*(u:ℂ))) (fun v:ℝ ↦Complex.exp (B*(v:ℂ)))]
  change atom A*atom B=_
  rw [atom_value,atom_value,←Complex.exp_add]

theorem pair_integrable (A B:ℂ):Integrable
    (fun p:P ↦Complex.exp (A*(p.1:ℂ)+B*(p.2:ℂ))) μ:=by
  simp_rw [Complex.exp_add]
  have I:Integrable (fun u:ℝ ↦Complex.exp (A*(u:ℂ))) stdGaussian:=by simpa using atom_i A 0
  have J:Integrable (fun u:ℝ ↦Complex.exp (B*(u:ℂ))) stdGaussian:=by simpa using atom_i B 0
  exact I.mul_prod J

def A(a b d:ℝ)(r s t:ℂ):ℂ:=r*(a:ℂ)+Complex.I*((b:ℂ)*s+(d:ℂ)*t)
def B(b d:ℝ)(s t:ℂ):ℂ:=(b:ℂ)*s+(d:ℂ)*t
def cSource(q:ℝ)(s t:ℂ):ℂ:=s+(q:ℂ)/2*t
def dSource(q:ℝ)(s t:ℂ):ℂ:=Complex.I*(s-(q:ℂ)/2*t)

theorem point_source (a b d q:ℝ)(r s t:ℂ)(p:State):
    r*x a p+s*y b p+t*z d q p=
      (A a b d r s t*(p.1.1:ℂ)+B b d s t*(p.1.2:ℂ))+
      (cSource q s t*(p.2.1:ℂ)+dSource q s t*(p.2.2:ℂ)):=by
  unfold x y z X Y A B cSource dSource
  ring

theorem source_integrable(a b d q:ℝ)(r s t:ℂ):Integrable
    (fun p:State ↦Complex.exp (r*x a p+s*y b p+t*z d q p)) measure:=by
  have H(p:State):Complex.exp (r*x a p+s*y b p+t*z d q p)=
      Complex.exp (A a b d r s t*(p.1.1:ℂ)+B b d s t*(p.1.2:ℂ))*
      Complex.exp (cSource q s t*(p.2.1:ℂ)+dSource q s t*(p.2.2:ℂ)):=by rw [point_source,Complex.exp_add]
  simp_rw [H]
  exact (pair_integrable (A a b d r s t) (B b d s t)).mul_prod (pair_integrable (cSource q s t) (dSource q s t))

theorem exponent_eq(a b d q:ℝ)(r s t:ℂ):
    A a b d r s t^2/2+B b d s t^2/2+cSource q s t^2/2+dSource q s t^2/2=E r s t a b d q:=by
  unfold A B cSource dSource E
  linear_combination (((b:ℂ)*s+(d:ℂ)*t)^2/2+(s-(q:ℂ)/2*t)^2/2)*Complex.I_sq

theorem true_joint(a b d q:ℝ)(r s t:ℂ):
    joint a b d q r s t=Complex.exp (E r s t a b d q):=by
  unfold joint
  simp_rw [point_source,Complex.exp_add]
  -- Keep the two inner pair exponentials unexpanded for Fubini.
  have H(p:State):
      (Complex.exp (A a b d r s t*(p.1.1:ℂ))*Complex.exp (B b d s t*(p.1.2:ℂ)))*
      (Complex.exp (cSource q s t*(p.2.1:ℂ))*Complex.exp (dSource q s t*(p.2.2:ℂ)))=
      Complex.exp (A a b d r s t*(p.1.1:ℂ)+B b d s t*(p.1.2:ℂ))*
      Complex.exp (cSource q s t*(p.2.1:ℂ)+dSource q s t*(p.2.2:ℂ)):=by rw [Complex.exp_add,Complex.exp_add]
  simp_rw [H]
  rw [integral_prod_mul (μ:=μ) (ν:=μ)
    (fun p:P ↦Complex.exp (A a b d r s t*(p.1:ℂ)+B b d s t*(p.2:ℂ)))
    (fun p:P ↦Complex.exp (cSource q s t*(p.1:ℂ)+dSource q s t*(p.2:ℂ))),
    pair_factor,pair_factor,←Complex.exp_add]
  congr 1
  calc
    _=A a b d r s t^2/2+B b d s t^2/2+cSource q s t^2/2+dSource q s t^2/2:=by ring
    _=_:=exponent_eq _ _ _ _ _ _ _

#print axioms true_joint
#print axioms source_integrable
end AdS5CFT4.Localization.SphereThreeGaussian

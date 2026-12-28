import AdS5CFT4.Localization.WallCoulombMirror
/-! Actual massive T[SU(2)] two-hyper Coulomb shifts at zero FI:
the two dimensionless hypermultiplet masses are +m and -m.
DFPY 1712.09384 Eq.(5.23-27) specifies shifts of all hyper
weights but not the scalar operator, with the same hemisphere
vacuum and conjugate gluing. The choice of signed X,Y conventions
is inherited unchanged from the genuine massless shift model. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.WallCoulomb
open WallHiggs (h)

def Xmass(m ℓ:ℝ)(f:Wave):Wave:=fun σ B=>
    ((u σ B+1/2+(m:ℂ)*Complex.I)*(u σ B+1/2-(m:ℂ)*Complex.I))/(-(ℓ:ℂ))*
    f (σ-Complex.I/2) (B-1)

theorem Xmass_iterate(m ℓ:ℝ)(f:Wave)(p:ℕ)(σ:ℂ)(B:ℤ):
    ((Xmass m ℓ)^[p]) f σ B=
      rise p (u σ B+(m:ℂ)*Complex.I)*rise p (u σ B-(m:ℂ)*Complex.I)/(-(ℓ:ℂ))^p *
      f (σ-Complex.I*(p:ℂ)/2) (B-p):=by
  induction p generalizing σ B with
  | zero=>simp [rise]
  | succ p IH=>
    rw [Function.iterate_succ_apply',Xmass,IH,uForward,rise,rise]
    rw [show σ-Complex.I/2-Complex.I*(p:ℂ)/2=σ-Complex.I*((p+1:ℕ):ℂ)/2 by push_cast;ring,
      show B-1-(p:ℤ)=B-(p+1:ℕ) by push_cast;ring,
      show u σ B+1+(m:ℂ)*Complex.I=u σ B+(m:ℂ)*Complex.I+1 by ring,
      show u σ B+1-(m:ℂ)*Complex.I=u σ B-(m:ℂ)*Complex.I+1 by ring,
      show u σ B+1/2+(m:ℂ)*Complex.I=u σ B+(m:ℂ)*Complex.I+1/2 by ring,
      show u σ B+1/2-(m:ℂ)*Complex.I=u σ B-(m:ℂ)*Complex.I+1/2 by ring]
    simp only [div_eq_mul_inv,pow_succ (-(ℓ:ℂ)) p,mul_inv_rev,mul_pow]
    ring

theorem neutral_mass(m ℓ:ℝ)(f:Wave)(p:ℕ)(σ:ℂ)(B:ℤ):
    ((Xmass m ℓ)^[p]) (((Y ℓ)^[p]) f) σ B=
      rise p (u σ B+(m:ℂ)*Complex.I)*rise p (u σ B-(m:ℂ)*Complex.I)/(ℓ:ℂ)^(2*p)*f σ B:=by
  rw [Xmass_iterate,Y_iterate,sub_add_cancel,sub_add_cancel]
  have H:(-(ℓ:ℂ))^p*(-(ℓ:ℂ))^p=(ℓ:ℂ)^(2*p):=by
    rw [←pow_add,show p+p=2*p by omega,pow_mul,neg_sq,←pow_mul]
  rw [div_mul_div_comm,H]
  ring

def massWeight(m σ:ℝ):ℂ:=(h (σ+m):ℂ)*(h (σ-m):ℂ)
def massDensity(m ℓ:ℝ)(p:ℕ)(σ:ℝ):ℂ:=
    massWeight m σ*(((Xmass m ℓ)^[p]) (((Y ℓ)^[p]) vacuum) (σ:ℂ) 0)
def massKernel(m:ℝ)(p:ℕ)(σ:ℝ):ℂ:=
    ((h (σ+m):ℂ)*rise p (((σ+m:ℝ):ℂ)*Complex.I))*
    ((h (σ-m):ℂ)*rise p (((σ-m:ℝ):ℂ)*Complex.I))
def pairGamma(p:ℕ)(σ:ℝ):ℂ:=
    Complex.Gamma ((p:ℂ)+1/2+(σ:ℂ)*Complex.I)*Complex.Gamma (1/2-(σ:ℂ)*Complex.I)

theorem charge_mass_density(m ℓ:ℝ)(p:ℕ)(σ:ℝ):
    massDensity m ℓ p σ=massKernel m p σ/(ℓ:ℂ)^(2*p):=by
  unfold massDensity
  rw [neutral_mass]
  unfold massWeight massKernel u vacuum
  push_cast
  rw [show Complex.I*(σ:ℂ)-(0:ℂ)/2+(m:ℂ)*Complex.I=((σ:ℂ)+(m:ℂ))*Complex.I by ring,
    show Complex.I*(σ:ℂ)-(0:ℂ)/2-(m:ℂ)*Complex.I=((σ:ℂ)-(m:ℂ))*Complex.I by ring]
  ring

theorem gamma_hyp(p:ℕ)(σ:ℝ):
    (h σ:ℂ)*rise p ((σ:ℂ)*Complex.I)=pairGamma p σ/(2*(π:ℂ)):=by
  have G:=rising_gamma p ((σ:ℂ)*Complex.I) (by simp [Complex.mul_re])
  rw [show (σ:ℂ)*Complex.I+1/2+(p:ℂ)=(p:ℂ)+1/2+(σ:ℂ)*Complex.I by ring] at G
  unfold pairGamma
  rw [G, mul_assoc,show (σ:ℂ)*Complex.I+1/2=1/2+(σ:ℂ)*Complex.I by ring,
    ←basepair,reflect_weight]
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
  <;>ring

theorem true_mass_kernel(m:ℝ)(p:ℕ)(σ:ℝ):
    massKernel m p σ=pairGamma p (σ+m)*pairGamma p (σ-m)/(4*(π:ℂ)^2):=by
  unfold massKernel
  rw [gamma_hyp,gamma_hyp]
  ring

#print axioms Xmass_iterate
#print axioms neutral_mass
#print axioms true_mass_kernel
end AdS5CFT4.Localization.WallCoulomb

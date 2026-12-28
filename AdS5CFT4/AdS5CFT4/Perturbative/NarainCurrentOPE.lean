import AdS5CFT4.Perturbative.NarainWickExponent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! On a positive real separation δ in the local chiral OPE
chart, the normalized field φ=X_L/√α' has free covariance
−(1/2)log δ. This covariance and bosonic Wick contraction
are the standard free-field physical input. We compute the
double and single pole coefficients from actual derivatives
and absolutely summable Wick exponentials; f is an arbitrary
smooth symbol for the uncontracted normal-ordered local jet.
This is a c=1 current algebra, not a GSO spacetime spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Complex Filter Topology

def cov(δ:ℝ):ℝ:=(-1/2)*Real.log δ

theorem cov_first(δ:ℝ):deriv cov δ=(-1/2)*δ⁻¹:=by
  unfold cov
  rw [deriv_const_mul_field,Real.deriv_log]

theorem cov_second(δ:ℝ):deriv (deriv cov) δ=(1/2)*(δ^2)⁻¹:=by
  rw [show deriv cov = fun x=>(-1/2)*x⁻¹ by funext x;exact cov_first x,
    deriv_const_mul_field,deriv_inv]
  ring

def J3(f:ℝ→ℂ)(x:ℝ):ℂ:=I*deriv f x
def V(q:ℂ)(f:ℝ→ℂ)(x:ℝ):ℂ:=cexp (I*q*f x)
def currentPair(f:ℝ→ℂ)(δ:ℝ):ℂ:=
  J3 f δ*J3 f 0+I^2*(-(deriv (deriv cov) δ:ℝ):ℝ)

theorem currentPair_exact(f:ℝ→ℂ)(δ:ℝ):
    currentPair f δ=J3 f δ*J3 f 0+(1/2:ℂ)/((δ:ℂ)^2):=by
  unfold currentPair
  rw [cov_second]
  push_cast
  rw [I_sq]
  ring

def currentVertex(q:ℂ)(f:ℝ→ℂ)(δ:ℝ):ℂ:=
  J3 f δ*V q f 0+I*(I*q)*(deriv cov δ:ℝ)*V q f 0

theorem currentVertex_exact(q:ℂ)(f:ℝ→ℂ)(δ:ℝ):
    currentVertex q f δ=J3 f δ*V q f 0+ (q/2)/(δ:ℂ)*V q f 0:=by
  unfold currentVertex
  rw [cov_first]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Genuine generating series over both uncontracted powers and
cross-contraction number at separated points. -/
def vertexPair(q r:ℂ)(f:ℝ→ℂ)(δ:ℝ):ℂ:=
  ∑' z,wickTerm (I*q) (I*r) (cov δ) (f δ) (f 0) z

theorem vertexPair_wick(q r:ℂ)(f:ℝ→ℂ)(δ:ℝ):
    vertexPair q r f δ=cexp (I*q*f δ)*cexp (I*r*f 0)*
      cexp (-q*r*(cov δ:ℝ)):=by
  unfold vertexPair
  rw [wick_exponential]
  have E:(I*q)*(I*r)*(cov δ:ℝ)= -q*r*(cov δ:ℝ):=by
    linear_combination q*r*(cov δ:ℝ)*I_sq
  rw [E]

theorem exp_log_two {δ:ℝ}(h:0<δ):
    cexp (2*(Real.log δ:ℂ))=(δ:ℂ)^2:=by
  have H:cexp (Real.log δ:ℂ)=(δ:ℂ):=by
    rw [←Complex.ofReal_exp,Real.exp_log h]
  -- express 2 log as two equal complex logarithmic terms
  rw [show 2*(Real.log δ:ℂ)=(Real.log δ:ℂ)+Real.log δ by ring,Complex.exp_add,H,pow_two]

theorem opposite_pair(f:ℝ→ℂ){δ:ℝ}(h:0<δ)(ε:ℂ)(he:ε^2=1):
    (δ:ℂ)^2*vertexPair (2*ε) (-2*ε) f δ=cexp (2*I*ε*(f δ-f 0)):=by
  rw [vertexPair_wick,show -(2*ε)*(-2*ε)*(cov δ:ℝ)= -2*(Real.log δ:ℂ) by
      unfold cov;push_cast;linear_combination -2*(Real.log δ:ℂ)*he,
    show -2*(Real.log δ:ℂ)= -(2*(Real.log δ:ℂ)) by ring,Complex.exp_neg,exp_log_two h]
  have H:(δ:ℂ)^2≠0:=pow_ne_zero _ (by exact_mod_cast h.ne')
  field_simp [H]
  rw [←Complex.exp_add]
  congr 1
  ring

theorem same_pair(f:ℝ→ℂ){δ:ℝ}(h:0<δ)(ε:ℂ)(he:ε^2=1):
    vertexPair (2*ε) (2*ε) f δ=(δ:ℂ)^2*cexp (2*I*ε*(f δ+f 0)):=by
  rw [vertexPair_wick,show -(2*ε)*(2*ε)*(cov δ:ℝ)=2*(Real.log δ:ℂ) by
    unfold cov;push_cast;linear_combination 2*(Real.log δ:ℂ)*he,exp_log_two h,
    ←Complex.exp_add]
  rw [mul_comm]
  congr 1
  congr 1
  ring

theorem opposite_symbol_jet(f:ℝ→ℂ){df:ℂ}(h:HasDerivAt f df 0)(ε:ℂ):
    HasDerivAt (fun δ=>cexp (2*I*ε*(f δ-f 0))) (2*I*ε*df) 0:=by
  have H:=((h.sub_const (f 0)).const_mul (2*I*ε)).cexp
  simpa using H

/-- The actual first Laurent coefficient at both charged OPEs:
J±(δ)J∓(0) has identity double pole and ±2J³ simple pole.
The arbitrary normal-ordered jet separates these coefficients. -/
theorem opposite_residue(f:ℝ→ℂ){df:ℂ}(h:HasDerivAt f df 0)(ε:ℂ)(he:ε^2=1):
    Tendsto (fun δ:ℝ=>((δ:ℂ)^2*vertexPair (2*ε) (-2*ε) f δ-1)/(δ:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (2*ε*J3 f 0)):=by
  have D:= (opposite_symbol_jet f h ε).tendsto_slope_zero_right
  have E:Tendsto (fun δ:ℝ=>(cexp (2*I*ε*(f δ-f 0))-1)/(δ:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (2*I*ε*df)):=by
    simpa [Complex.real_smul,div_eq_mul_inv,mul_comm] using D
  have H:Tendsto (fun δ:ℝ=>((δ:ℂ)^2*vertexPair (2*ε) (-2*ε) f δ-1)/(δ:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (2*I*ε*df)):=E.congr' (by
    filter_upwards [self_mem_nhdsWithin] with δ hd
    rw [opposite_pair f hd ε he])
  rw [J3,h.deriv,show 2*ε*(I*df)=2*I*ε*df by ring]
  exact H

#print axioms currentPair_exact
#print axioms currentVertex_exact
#print axioms opposite_residue
#print axioms same_pair
end AdS5CFT4.Perturbative.Narain

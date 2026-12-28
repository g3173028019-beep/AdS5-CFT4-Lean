import Mathlib

/-! Exact pole-reduced normalization of the new finite-coupling
structure-constant conjecture of Ekhammar–Georgoudis–Gromov
arXiv:2611.21843v1, Fig.1 and Sec. IV (bottom normalisation).
d is the spin-two, twist-two Konishi DESCENDANT dimension (tree d=4),
not the Konishi scalar primary dimension d−2 (tree 2).
The state-dependent product N*A and pole-free bottom data are external
physical inputs; the following Gamma cancellations are independent
mathematical identities, not a QSC or TBA computation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Real
set_option backward.isDefEq.respectTransparency false

def binomR(n k:ℝ):ℝ:=Gamma (n+1)/(Gamma (k+1)*Gamma (n-k+1))
def central(d:ℝ):ℝ:=binomR d (d/2)
def tension(g:ℝ):ℝ:=4*Real.pi*g
def ep:ℝ:=exp (-2*eulerMascheroniConstant)
def plusG(p d:ℝ):ℝ:=Gamma (p+1+d/2)
def minusG(p d:ℝ):ℝ:=Gamma (p+1-d/2)

/-- Figure 1's actual coefficient multiplying the physical Cp. -/
def prefactor(p d:ℝ):ℝ:=
  d*(d^2-4)*central d*binomR (2*p) (p+d/2)/(4*p*(p-1)*binomR (2*p) p)
/-- Sec. IV's actual coefficient multiplying the raw bottom Bp. -/
def bottomNorm(p d g:ℝ):ℝ:=
  tension g*ep*Gamma (p-1)*Gamma (p+1)*d*(d^2-4)/
    (sqrt (d^2-1)*minusG p d*plusG p d)
def physicalC(p d g na cb:ℝ):ℝ:=na*(cb/bottomNorm p d g)
def reducedSquare(p d g na cb:ℝ):ℝ:=
  (prefactor p d*physicalC p d g na cb)^2/(d-1)

theorem gamma_factor(p:ℝ)(P:1<p):
    Gamma (p+1)=p*(p-1)*Gamma (p-1):=by
  have A:=Gamma_add_one (show p≠0 by linarith)
  have B:=Gamma_add_one (show p-1≠0 by linarith)
  rw [show p-1+1=p by ring] at B
  rw [A,B]
  ring

theorem binomial_ratio(p d:ℝ)(P:1<p)(Q:minusG p d≠0)(R:plusG p d≠0):
    binomR (2*p) (p+d/2)/binomR (2*p) p=
      Gamma (p+1)^2/(minusG p d*plusG p d):=by
  unfold binomR
  rw [show p+d/2+1=p+1+d/2 by ring,
      show 2*p-(p+d/2)+1=p+1-d/2 by ring,
      show 2*p-p+1=p+1 by ring]
  change Gamma (2*p+1)/(plusG p d*minusG p d)/(Gamma (2*p+1)/(Gamma (p+1)*Gamma (p+1)))=_
  have A:Gamma (p+1)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have B:Gamma (2*p+1)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  field_simp [A,B,Q,R] <;>ring

theorem prefactor_readout(p d:ℝ)(P:1<p)(Q:minusG p d≠0)(R:plusG p d≠0):
    prefactor p d=d*(d^2-4)*central d*(Gamma (p+1)^2/(minusG p d*plusG p d))/
      (4*p*(p-1)):=by
  unfold prefactor
  rw [←binomial_ratio p d P Q R, div_mul_eq_div_div]
  simp only [div_eq_mul_inv]
  ring

theorem bottom_nonzero(p d g:ℝ)(P:1<p)(D:4<d)(G:0<g)
    (Q:minusG p d≠0)(R:plusG p d≠0):bottomNorm p d g≠0:=by
  unfold bottomNorm tension ep
  have M:0<d^2-4:=by nlinarith
  have N:0<d^2-1:=by linarith
  have A:0<Gamma (p-1):=Gamma_pos_of_pos (by linarith)
  have B:0<Gamma (p+1):=Gamma_pos_of_pos (by linarith)
  exact div_ne_zero (by positivity)
    (mul_ne_zero (mul_ne_zero (sqrt_ne_zero'.mpr N) Q) R)

theorem independent_cancellation(p d g:ℝ)(P:1<p)(D:4<d)(G:0<g)
    (Q:minusG p d≠0)(R:plusG p d≠0):
    prefactor p d/bottomNorm p d g=
      central d*sqrt (d^2-1)/(4*tension g*ep):=by
  rw [prefactor_readout p d P Q R]
  unfold bottomNorm
  have A:Gamma (p-1)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have B:p≠0:=by linarith
  have C:p-1≠0:=by linarith
  have V:tension g≠0:=by unfold tension;positivity
  have E:ep≠0:=by unfold ep;positivity
  have T:d^2-4≠0:=by nlinarith
  have U:sqrt (d^2-1)≠0:=by apply sqrt_ne_zero'.mpr; nlinarith
  have J:d≠0:=by linarith
  rw [gamma_factor p P]
  field_simp [A,B,C,V,E,T,U,J,Q,R] <;>ring

theorem physical_readout(p d g na cb:ℝ)(P:1<p)(D:4<d)(G:0<g)
    (Q:minusG p d≠0)(R:plusG p d≠0):
    reducedSquare p d g na cb=
      (d+1)*(central d)^2*exp (4*eulerMascheroniConstant)*(na*cb)^2/(16*(tension g)^2):=by
  unfold reducedSquare physicalC
  rw [show prefactor p d*(na*(cb/bottomNorm p d g))=
      (prefactor p d/bottomNorm p d g)*(na*cb) by ring,
    independent_cancellation p d g P D G Q R]
  have E:ep^2=exp (-4*eulerMascheroniConstant):=by unfold ep;rw [pow_two,←exp_add];congr 1;ring
  have F:ep^2*exp (4*eulerMascheroniConstant)=1:=by rw [E,←exp_add];simp
  have J:sqrt (d^2-1)^2=d^2-1:=sq_sqrt (by nlinarith)
  have V:tension g≠0:=by unfold tension;positivity
  have W:ep≠0:=by unfold ep;positivity
  have K:d-1≠0:=by linarith
  have F' : exp (4*eulerMascheroniConstant)=(ep^2)⁻¹:=by
    rw [←one_div]
    exact (eq_div_iff (pow_ne_zero 2 W)).mpr (by simpa [mul_comm] using F)
  rw [F']
  simp only [mul_pow,div_pow,J]
  field_simp [V,W,K] <;>ring

/-- The source's reduced coefficient can be evaluated without the two
bridge-dependent Gamma poles: real analytic continuation in d>4 of
this expression uses no division by a Gamma of negative argument. -/
def poleFreeRegression(d g na cb:ℝ):ℝ:=
  (d+1)*(central d)^2*exp (4*eulerMascheroniConstant)*(na*cb)^2/(16*(tension g)^2)

theorem positive_gamma_continuous :
    ContinuousOn Gamma (Set.Ioi (0:ℝ)):=by
  intro x X
  exact (hasDerivAt_Gamma_of_pos X).continuousAt.continuousWithinAt

theorem pole_free_continuous(g na cb:ℝ)(G:0<g):
    ContinuousOn (fun d=>poleFreeRegression d g na cb) (Set.Ioi (4:ℝ)):=by
  have H:ContinuousOn central (Set.Ioi (4:ℝ)):=by
    unfold central binomR
    apply ContinuousOn.div
    · exact positive_gamma_continuous.comp (by fun_prop)
        (fun x X=>by exact show 0<x+1 by linarith [show 4<x from X])
    · apply ContinuousOn.mul <;> apply positive_gamma_continuous.comp (by fun_prop)
      · intro x X
        exact show 0<x/2+1 by linarith [show 4<x from X]
      · intro x X
        exact show 0<x-x/2+1 by linarith [show 4<x from X]
    · intro x X
      exact mul_ne_zero (Gamma_pos_of_pos (by linarith [show 4<x from X])).ne'
        (Gamma_pos_of_pos (by linarith [show 4<x from X])).ne'
  unfold poleFreeRegression
  fun_prop

/-- At tree level the source unit-norm spin-two structure constant
is C₂²=1/6; its displayed reduced coefficient is therefore exactly 2. -/
theorem tree_normalization:
    (prefactor 2 4)^2*(1/6)/(4-1)=2 := by
  have A:Gamma 5=24:=by norm_num [show (5:ℝ)=↑(4:ℕ)+1 by norm_num,Gamma_nat_eq_factorial,Nat.factorial]
  have B:Gamma 3=2:=by simpa using Gamma_nat_eq_factorial 2
  norm_num [prefactor,central,binomR,A,B,Gamma_one]

/-- Rounded published values (arXiv:2611.21843v1, Table S1).
These are exact decimal encodings of reported numerical data, NOT a
proof that the actual finite-g QSC state has these observables. -/
def gHalfDatum : ℝ×ℝ×ℝ×ℝ := (1/2,5.71272342479,0.221996178403219909,0.973849931347)
def gOneDatum : ℝ×ℝ×ℝ×ℝ := (1,7.60407071705,0.1109000219616023647,0.995824839906)
def datumReadout (p:ℝ×ℝ×ℝ×ℝ):ℝ :=
  poleFreeRegression p.2.1 p.1 p.2.2.1 p.2.2.2

#print axioms independent_cancellation
#print axioms physical_readout
#print axioms pole_free_continuous
#print axioms tree_normalization
end AdS5CFT4.Perturbative.KonishiSOv

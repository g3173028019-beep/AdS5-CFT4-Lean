import AdS5CFT4.Perturbative.GiantMagnonFluctJet
/-! # Actual stationary giant-magnon physical sphere modes.
The three transverse polarizations have the scalar Pöschl–Teller
operator. The fourth lies in the rotating meridian of R×S²: retain
all three Cartesian coefficients, their exact tangent and Virasoro
conditions, rather than treating it as another free scalar.
Source arXiv:0704.2389 Eqs.(2.13),(2.20),(2.22). -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Fluct
open Complex Real Filter
open scoped Topology

def qJ (k : ℂ) (u : ℝ) : J := add (K k) (mul (K I) (jW u))
theorem goodQ (k : ℂ) : Good (qJ k) := goodAdd (goodK k) (goodMul (goodK I) goodW)

def ptJ (k : ℂ) (u : ℝ) : J := mul (qJ k u) (jPlane k u)
theorem goodPT (k : ℂ) : Good (ptJ k) := goodMul (goodQ k) (goodPlane k)

theorem pt_equation (k : ℂ) (u : ℝ) :
    -(deriv (deriv (fun x=>(ptJ k x).val)) u)+(1-2*H u^2)*(ptJ k u).val=
    (1+k^2)*(ptJ k u).val := by
  rw [actual_second (goodPT k)]
  unfold ptJ qJ mul add K jW jPlane
  dsimp
  linear_combination -2*k*H u^2*plane k u*Complex.I_sq

/-- Rotating meridian components along a=(cos t,sin t,0),
b=(-sin t,cos t,0), n. Actual background is w b+h n. -/
def rJ (k : ℂ) (u : ℝ) : J := add (mul (K k) (jW u)) (K I)
theorem goodR (k : ℂ) : Good (rJ k) := goodAdd (goodMul (goodK k) goodW) (goodK I)

def U (o : ℂ) (u : ℝ) : J := mul (K o) (jH u)
def V (k : ℂ) (u : ℝ) : J := mul (K (-1)) (mul (jH u) (rJ k u))
def N (k : ℂ) (u : ℝ) : J := mul (jW u) (rJ k u)

theorem goodU (o : ℂ) : Good (U o) := goodMul (goodK o) goodH
theorem goodV (k : ℂ) : Good (V k) := goodMul (goodK (-1)) (goodMul goodH (goodR k))
theorem goodN (k : ℂ) : Good (N k) := goodMul goodW (goodR k)

def spatialD (k : ℂ) (a : J) := a.d+I*k*a.val
def spatialDD (k : ℂ) (a : J) := a.dd+2*I*k*a.d-k^2*a.val

theorem actual_spatial_first {f : ℝ→J} (F : Good f) (k : ℂ) (u : ℝ) :
    HasDerivAt (fun x=>(f x).val*plane k x) (spatialD k (f u)*plane k u) u := by
  apply (((F u).1).mul (plane_jet k u)).congr_deriv
  unfold spatialD;ring
theorem actual_spatial_second {f : ℝ→J} (F : Good f) (k : ℂ) (u : ℝ) :
    deriv (deriv (fun x=>(f x).val*plane k x)) u=spatialDD k (f u)*plane k u := by
  have E : deriv (fun x=>(f x).val*plane k x)=fun x=>spatialD k (f x)*plane k x :=
    funext fun x=>(actual_spatial_first F k x).deriv
  rw [E]
  have D:=((F u).2.add ((F u).1.const_mul (I*k))).mul (plane_jet k u)
  exact (D.congr_deriv (by unfold spatialDD
                           simp only [Pi.add_apply]
                           linear_combination k^2*(f u).val*plane k u*Complex.I_sq)).deriv

def tA (o : ℂ) (a b : J) := -I*o*a.val-b.val
def tB (o : ℂ) (a b : J) := a.val-I*o*b.val
def tN (o : ℂ) (n : J) := -I*o*n.val

def boxA (k o : ℂ) (u : ℝ) : ℂ :=
  (-o^2-2*H u^2)*(U o u).val+2*I*o*(V k u).val-spatialDD k (U o u)
def boxB (k o : ℂ) (u : ℝ) : ℂ :=
  (-o^2-2*H u^2)*(V k u).val-2*I*o*(U o u).val-spatialDD k (V k u)
def boxN (k o : ℂ) (u : ℝ) : ℂ :=
  (-o^2+1-2*H u^2)*(N k u).val-spatialDD k (N k u)

theorem tangent (k : ℂ) (u : ℝ) : W u*(V k u).val+H u*(N k u).val=0 := by
  simp [V,N,rJ,mul,add,K,jH,jW];ring

/-- The tangent projection of the true rotating-frame Hessian vanishes. -/
theorem physical_meridian (k o : ℂ) (S : o^2=k^2+1) (u : ℝ) :
    boxA k o u=0 ∧ -H u*boxB k o u+W u*boxN k o u=0 := by
  refine ⟨?_,?_⟩
  · unfold boxA U V spatialDD rJ mul add K jH jW
    dsimp
    linear_combination -H u*o*S-2*H u*o*Complex.I_sq
  · unfold boxB boxN U V N spatialDD rJ mul add K jH jW
    dsimp
    linear_combination
      (-2*H u^2*I*k^2+2*H u^2*k*W u+I*k^2-I*o^2+I+
      k^3*W u-k*o^2*W u+k*W u)*unit u+
      (2*H u^2*I-I-k*W u)*S

/-- Both physical first-variation worldsheet constraints. -/
theorem linear_Virasoro (k o : ℂ) (S : o^2=k^2+1) (u : ℝ) :
    -W u*tA o (U o u) (V k u)+H u^2*spatialD k (V k u)-
      H u*W u*spatialD k (N k u)=0 ∧
    -W u*spatialD k (U o u)+H u^2*tB o (U o u) (V k u)-
      H u*W u*tN o (N k u)=0 := by
  refine ⟨?_,?_⟩
  · unfold tA spatialD U V N rJ mul add K jH jW
    dsimp
    linear_combination -H u*k*(H u^2+I^2+I*k*W u+1)*unit u+
      H u*I*W u*S-H u*k*Complex.I_sq
  · unfold tB tN spatialD U V N rJ mul add K jH jW
    dsimp
    linear_combination H u*o*(I^2+I*k*W u+1)*unit u+
      H u*o*Complex.I_sq

end AdS5CFT4.Perturbative.GiantMagnon.Fluct
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.pt_equation
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.physical_meridian
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.linear_Virasoro

import AdS5CFT4.Perturbative.GiantMagnonFluctBoson
/-! # True time/space derivatives of the rotating meridian mode.
The three co-rotating projections become literal Cartesian waves
when tested against any fixed Cartesian covector a,b,d. This verifies
the previously checked tangent Hessian and Virasoro formulas for
actual derivatives rather than independently assigned coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Fluct
open Complex Real

def RA (a b : ℂ) (t : ℝ) : ℂ := a*(Real.cos t:ℂ)+b*(Real.sin t:ℂ)
def RB (a b : ℂ) (t : ℝ) : ℂ := -a*(Real.sin t:ℂ)+b*(Real.cos t:ℂ)
theorem RAjet (a b : ℂ) (t : ℝ) : HasDerivAt (RA a b) (RB a b t) t := by
  have A:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  have B:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
  have D:=(A.const_mul a).add (B.const_mul b)
  convert D using 1
  · funext x;rfl
  · simp [RA,RB] <;>ring

theorem RBjet (a b : ℂ) (t : ℝ) : HasDerivAt (RB a b) (-RA a b t) t := by
  have A:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  have B:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
  have D:=(B.const_mul (-a)).add (A.const_mul b)
  convert D using 1
  · funext x;rfl
  · simp [RA,RB] <;>ring

def raJ (a b : ℂ) (t : ℝ) : J := ⟨RA a b t,RB a b t,-RA a b t⟩
def rbJ (a b : ℂ) (t : ℝ) : J := ⟨RB a b t,-RA a b t,-RB a b t⟩
theorem goodRA (a b : ℂ) : Good (raJ a b) := fun t=>⟨RAjet a b t,RBjet a b t⟩
theorem goodRB (a b : ℂ) : Good (rbJ a b) := fun t=>⟨RBjet a b t,(RAjet a b t).neg⟩

def observe (a b d k o : ℂ) (t u : ℝ) :=
  (RA a b t*(U o u).val+RB a b t*(V k u).val+d*(N k u).val)*plane (-o) t*plane k u

def temporalJ (a b d k o : ℂ) (u t : ℝ) : J :=
  add (add (mul (raJ a b t) (K (U o u).val))
    (mul (rbJ a b t) (K (V k u).val))) (K (d*(N k u).val))
theorem goodTemporal (a b d k o : ℂ) (u : ℝ) :
    Good (temporalJ a b d k o u) :=
  goodAdd (goodAdd (goodMul (goodRA a b) (goodK _))
    (goodMul (goodRB a b) (goodK _))) (goodK _)

def spatialJ (a b d k o : ℂ) (t u : ℝ) : J :=
  add (add (mul (K (RA a b t)) (U o u)) (mul (K (RB a b t)) (V k u)))
    (mul (K d) (N k u))
theorem goodSpatial (a b d k o : ℂ) (t : ℝ) :
    Good (spatialJ a b d k o t) :=
  goodAdd (goodAdd (goodMul (goodK _) (goodU o)) (goodMul (goodK _) (goodV k)))
    (goodMul (goodK d) (goodN k))

theorem time_derivative (a b d k o : ℂ) (t u : ℝ) :
    HasDerivAt (fun x=>observe a b d k o x u)
      ((RA a b t*tA o (U o u) (V k u)+RB a b t*tB o (U o u) (V k u)+d*tN o (N k u))*
       plane (-o) t*plane k u) t := by
  have D:=(actual_spatial_first (goodTemporal a b d k o u) (-o) t).mul_const (plane k u)
  convert D using 1
  · funext x;rfl
  · simp [temporalJ,raJ,rbJ,K,add,mul,tA,tB,tN,spatialD] <;>ring_nf <;>simp

theorem space_derivative (a b d k o : ℂ) (t u : ℝ) :
    HasDerivAt (fun x=>observe a b d k o t x)
      ((RA a b t*spatialD k (U o u)+RB a b t*spatialD k (V k u)+d*spatialD k (N k u))*
       plane (-o) t*plane k u) u := by
  have D:=(actual_spatial_first (goodSpatial a b d k o t) k u).mul_const (plane (-o) t)
  convert D using 1
  · funext x;unfold observe spatialJ mul add K;dsimp;ring
  · simp [spatialJ,K,add,mul,spatialD];ring

theorem actual_rotating_Hessian (a b d k o : ℂ) (t u : ℝ) :
    deriv (deriv (fun x=>observe a b d k o x u)) t-
    deriv (deriv (fun x=>observe a b d k o t x)) u+
      (1-2*H u^2)*observe a b d k o t u=
    (RA a b t*boxA k o u+RB a b t*boxB k o u+d*boxN k o u)*
      plane (-o) t*plane k u := by
  let Tj := fun x=>mul (mul (temporalJ a b d k o u x) (jPlane (-o) x)) (K (plane k u))
  let Xj := fun x=>mul (mul (spatialJ a b d k o t x) (jPlane k x)) (K (plane (-o) t))
  have T : Good Tj:=goodMul (goodMul (goodTemporal a b d k o u) (goodPlane (-o))) (goodK _)
  have X : Good Xj:=goodMul (goodMul (goodSpatial a b d k o t) (goodPlane k)) (goodK _)
  have E1:(fun x=>observe a b d k o x u)=(fun x=>(Tj x).val) := rfl
  have E2:(fun x=>observe a b d k o t x)=(fun x=>(Xj x).val) := by
    funext x;unfold observe Xj spatialJ jPlane mul add K;dsimp;ring
  rw [E1,E2,actual_second T,actual_second X]
  simp [Tj,Xj,temporalJ,spatialJ,raJ,rbJ,K,add,mul,jPlane,boxA,boxB,boxN,
    spatialDD,observe]
  ring

end AdS5CFT4.Perturbative.GiantMagnon.Fluct
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.actual_rotating_Hessian

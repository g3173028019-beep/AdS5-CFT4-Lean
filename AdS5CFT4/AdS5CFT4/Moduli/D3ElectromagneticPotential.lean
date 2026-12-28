import AdS5CFT4.Moduli.D3ElectromagneticLagrangeVariation
import AdS5CFT4.Moduli.D3ElectromagneticMaxwell
/-! Actual real coordinate potential, not independent unspecified
E and B variations. First derivative uses the original four
constant coordinate directions; the second derivatives commute
for actual C2 potentials. The DBI first variation at each point
is now the true potential-induced electric/magnetic variation.
-/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real Gauge UpperHalfPlane
open scoped UpperHalfPlane ContDiff

def scalarD(f:Point→ℝ)(μ:Space)(x:Point):ℝ:=fderiv ℝ f x (direction μ)

theorem scalarD_lin(a b:ℝ){f g:Point→ℝ}(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(μ:Space)(x:Point):
    scalarD (fun p=>a*f p+b*g p) μ x=a*scalarD f μ x+b*scalarD g μ x:=
  original_linear_derivative a b (f:=fun x _=>f x) (g:=fun x _=>g x) (fun _=>hf) (fun _=>hg) μ 0 x

theorem scalarD_add {f g:Point→ℝ}(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(μ:Space)(x:Point):
    scalarD (fun p=>f p+g p) μ x=scalarD f μ x+scalarD g μ x:=by simpa using scalarD_lin 1 1 hf hg μ x

theorem scalarD_sub {f g:Point→ℝ}(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(μ:Space)(x:Point):
    scalarD (fun p=>f p-g p) μ x=scalarD f μ x-scalarD g μ x:=by
  simpa [sub_eq_add_neg] using scalarD_lin 1 (-1) hf hg μ x

theorem scalarD_mul {f g:Point→ℝ}(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(μ:Space)(x:Point):
    scalarD (fun p=>f p*g p) μ x=scalarD f μ x*g x+f x*scalarD g μ x:=by
  unfold scalarD
  rw [fderiv_fun_mul (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
  change f x*(fderiv ℝ g x) (direction μ)+g x*(fderiv ℝ f x) (direction μ)=_
  ring

theorem scalarD_C1 {f:Point→ℝ}(hf:ContDiff ℝ 2 f)(μ:Space):ContDiff ℝ 1 (scalarD f μ):=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem scalarD_commute {f:Point→ℝ}(hf:ContDiff ℝ 2 f)(μ ν:Space)(x:Point):
    scalarD (scalarD f ν) μ x=scalarD (scalarD f μ) ν x:=by
  have h:=VectorField.fderiv_apply_lieBracket (x:=x) hf.contDiffAt
    (by simp : minSmoothness ℝ 2 ≤ (2:ℕ∞ω))
    (differentiableAt_const (c:=direction μ)) (differentiableAt_const (c:=direction ν))
  unfold scalarD
  apply sub_eq_zero.mp
  simpa [VectorField.lieBracket] using h.symm

abbrev Potential:=Point→(Space→ℝ)
def PotentialC1(A:Potential):Prop:=∀μ:Space,ContDiff ℝ 1 (fun p:Point=>A p μ)
def PotentialC2(A:Potential):Prop:=∀μ:Space,ContDiff ℝ 2 (fun p:Point=>A p μ)
def spatialPotential(A:Potential):Field:=fun x i=>A x i.succ
def timePotential(A:Potential):Point→ℝ:=fun x=>A x 0
def gradScalar(f:Point→ℝ)(x:Point):Vec:=fun i=>scalarD f i.succ x

def truePotentialF(A:Potential)(i j:Space)(x:Point):ℝ:=scalarD (fun p=>A p j) i x-scalarD (fun p=>A p i) j x

theorem actual_potential_Bianchi {A:Potential}(hA:PotentialC2 A)(i j k:Space)(x:Point):
    scalarD (truePotentialF A j k) i x+scalarD (truePotentialF A k i) j x+scalarD (truePotentialF A i j) k x=0:=by
  unfold truePotentialF
  rw [scalarD_sub (scalarD_C1 (hA k) j) (scalarD_C1 (hA j) k),
    scalarD_sub (scalarD_C1 (hA i) k) (scalarD_C1 (hA k) i),
    scalarD_sub (scalarD_C1 (hA j) i) (scalarD_C1 (hA i) j),
    scalarD_commute (hA k) i j,scalarD_commute (hA j) i k,scalarD_commute (hA i) j k]
  ring

def EPotential(A:Potential):Field:=fun x=>dtField (spatialPotential A) x-gradScalar (timePotential A) x
def BPotential(A:Potential):Field:=curlField (spatialPotential A)

theorem actual_potential_F_entries(A:Potential)(x:Point):
    (∀i:Fin 3,EPotential A x i=truePotentialF A 0 i.succ x) ∧
    BPotential A x 0=truePotentialF A 2 3 x ∧ BPotential A x 1=truePotentialF A 3 1 x ∧
    BPotential A x 2=truePotentialF A 1 2 x:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i;rfl
  · rfl
  · rfl
  · rfl

def potentialPath(A a:Potential)(t:ℝ):Potential:=fun x μ=>A x μ+t*a x μ

theorem actual_E_path {A a:Potential}(A1:PotentialC1 A)(a1:PotentialC1 a)(t:ℝ)(x:Point):
    EPotential (potentialPath A a t) x=path (EPotential A x) (EPotential a x) t:=by
  funext i
  change scalarD (fun p=>A p i.succ+t*a p i.succ) 0 x-scalarD (fun p=>A p 0+t*a p 0) i.succ x=_
  -- Both terms are ordinary linear directional derivatives.
  have D(μ j:Space):scalarD (fun p=>A p j+t*a p j) μ x=scalarD (fun p=>A p j) μ x+t*scalarD (fun p=>a p j) μ x:=by
    simpa using scalarD_lin 1 t (A1 j) (a1 j) μ x
  rw [D,D]
  unfold path EPotential gradScalar dtField dCoord spatialPotential timePotential scalarD
  simp only [Pi.sub_apply]
  ring

theorem actual_B_path {A a:Potential}(A1:PotentialC1 A)(a1:PotentialC1 a)(t:ℝ)(x:Point):
    BPotential (potentialPath A a t) x=path (BPotential A x) (BPotential a x) t:=by
  have H:spatialPotential (potentialPath A a t)=linField 1 t (spatialPotential A) (spatialPotential a):=by
    funext p i;simp [spatialPotential,potentialPath,linField,linVec]
  have C:C1Field (spatialPotential A):=fun i=>A1 i.succ
  have D:C1Field (spatialPotential a):=fun i=>a1 i.succ
  rw [BPotential,H,curl_linear 1 t C D]
  funext i;unfold linVec path BPotential;ring

def potentialD(τ:ℍ)(A:Potential):Field:=fun x=>canonicalD τ.im τ.re (EPotential A x) (BPotential A x)
def potentialH(τ:ℍ)(A:Potential):Field:=fun x=>physicalMagFrom τ.im τ.re (potentialD τ A x) (BPotential A x)
def localD3Density(α:ℝ)(τ:ℍ)(A:Potential)(x:Point):ℝ:=rawD3 α τ.im τ.re (EPotential A x) (BPotential A x)

theorem physical_potential_variation {α:ℝ}(ap:0<α)(τ:ℍ){A a:Potential}(A1:PotentialC1 A)(a1:PotentialC1 a)(x:Point)
    (rad:0<einsteinRad τ.im (EPotential A x) (BPotential A x)):
    HasDerivAt (fun t=>localD3Density α τ (potentialPath A a t) x)
      (μ3 α*(dot (potentialD τ A x) (EPotential a x)-dot (potentialH τ A x) (BPotential a x))) 0:=by
  have H:(fun t=>localD3Density α τ (potentialPath A a t) x)=
    fun t=>rawD3 α τ.im τ.re (path (EPotential A x) (EPotential a x) t) (path (BPotential A x) (BPotential a x) t):=by
    funext t;rw [localD3Density,actual_E_path A1 a1,actual_B_path A1 a1]
  rw [H]
  exact actual_rawD3_joint_variation τ.im_pos ap τ.re rad _ _
#print axioms actual_potential_Bianchi
#print axioms physical_potential_variation
end AdS5CFT4.Moduli.D3BornInfeld

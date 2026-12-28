import AdS5CFT4.Gauge.CartanChiralKinetic
/-! Actual selected Lorentzian Maxwell + symmetric Cartan CS variation.
Vary the response A¹_z=a(r)+η e(r,x); transverse dependence of the
test field is essential: the two explicit CS divergences supply the
factor three. We retain the original radial surface coefficient as
well as the bulk Euler source. No assumption that canonical and
gauge-invariant (Maxwell) currents coincide. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real
def point (r x:ℝ):Pnt:=![0,r,x,0,0]
@[simp] theorem point_r (r x:ℝ):point r x 1=r:=by rfl
@[simp] theorem point_x (r x:ℝ):point r x 2=x:=by rfl
def varied (a:ℝ→ℝ) (e:ℝ→ℝ→ℝ) (η r x:ℝ):ℝ:=a r+η*e r x
def actionDensity (κ U V W χ B:ℝ) (a:ℝ→ℝ→ℝ) (b:ℝ→ℝ) (P:Pnt):ℝ:=
  originalMaxwell U V W χ (exterior (A1 a) P)+originalCS κ a b B P
def actionVariation (κ K B p b db e er ex x:ℝ):ℝ:=
  -K*p*er+κ*B*(e*db-b*er-x*db*ex)
theorem actual_variation {a b:ℝ→ℝ} {e:ℝ→ℝ→ℝ} {r x p db er ex:ℝ}
    (A:HasDerivAt a p r) (D:HasDerivAt b db r)
    (Er:HasDerivAt (fun t=>e t x) er r) (Ex:HasDerivAt (e r) ex x)
    (κ U V W χ B:ℝ):
    HasDerivAt (fun η=>actionDensity κ U V W χ B (varied a e η) b (point r x))
      (actionVariation κ (radialK U V W χ) B p (b r) db (e r x) er ex x) 0:=by
  have AR(η:ℝ):HasDerivAt (fun t=>varied a e η t ((point r x) 2)) (p+η*er) ((point r x) 1):=by
    simp only [point_r,point_x,varied]
    exact A.fun_add (Er.const_mul η)
  have AX(η:ℝ):HasDerivAt (varied a e η ((point r x) 1)) (η*ex) ((point r x) 2):=by
    simp only [point_r,point_x,varied]
    exact (Ex.const_mul η).const_add (a r)
  have DB:HasDerivAt b db ((point r x) 1):=by simpa only [point_r] using D
  have E(η:ℝ):actionDensity κ U V W χ B (varied a e η) b (point r x)=
      -radialK U V W χ*(p+η*er)^2/2-transverseK U V W χ*(η*ex)^2/2+
        κ*B*((a r+η*e r x)*db-b r*(p+η*er)-x*db*(η*ex)):=by
    unfold actionDensity
    rw [actual_kinetic_density (AR η) (AX η),original_CS_density B (AR η) (AX η) DB]
    simp [varied]
  let K:=radialK U V W χ
  let T:=transverseK U V W χ
  let c0:= -K*p^2/2+κ*B*(a r*db-b r*p)
  let c1:=actionVariation κ K B p (b r) db (e r x) er ex x
  let c2:= -K*er^2/2-T*ex^2/2
  have P(η:ℝ):actionDensity κ U V W χ B (varied a e η) b (point r x)=c0+η*c1+η^2*c2:=by
    rw [E]
    unfold c0 c1 c2 K T actionVariation
    ring
  simp_rw [P]
  change HasDerivAt (fun η:ℝ=>c0+η*c1+η^2*c2) c1 0
  apply ((((hasDerivAt_id' (0:ℝ)).mul_const c1).const_add c0).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const c2)).congr_deriv
  norm_num
def radialSurface (κ B p b e:ℝ):ℝ:= -p*e-κ*B*b*e
def transverseSurface (κ B db x e:ℝ):ℝ:= -κ*B*x*db*e
theorem euler_boundary_split {b P:ℝ→ℝ} {e:ℝ→ℝ→ℝ} {r x db dp er ex:ℝ}
    (D:HasDerivAt b db r) (Dp:HasDerivAt P dp r)
    (Er:HasDerivAt (fun t=>e t x) er r) (Ex:HasDerivAt (e r) ex x) (κ B:ℝ):
    -P r*er+κ*B*(e r x*db-b r*er-x*db*ex)-
      deriv (fun s=>radialSurface κ B (P s) (b s) (e s x)) r-
      deriv (fun s=>transverseSurface κ B db s (e r s)) x=
        (dp+3*κ*B*db)*e r x:=by
  have R:HasDerivAt (fun s=>radialSurface κ B (P s) (b s) (e s x))
      (-dp*e r x-P r*er-κ*B*(db*e r x+b r*er)) r:=by
    unfold radialSurface
    apply ((Dp.neg.fun_mul Er).fun_sub ((D.const_mul (κ*B)).fun_mul Er)).congr_deriv
    simp only [Pi.neg_apply];ring
  have T:HasDerivAt (fun s=>transverseSurface κ B db s (e r s))
      (-κ*B*db*(e r x+x*ex)) x:=by
    unfold transverseSurface
    apply ((((hasDerivAt_id' x).const_mul (-κ*B)).mul_const db).fun_mul Ex).congr_deriv
    ring
  rw [R.deriv,T.deriv]
  ring
theorem all_unit_tests_euler (κ B Pp db:ℝ):
    (∀e:ℝ,(Pp+3*κ*B*db)*e=0) ↔ Pp+3*κ*B*db=0:=by
  constructor
  · intro H;simpa using H 1
  · intro H e;rw [H,zero_mul]
#print axioms actual_variation
#print axioms euler_boundary_split
end AdS5CFT4.Gauge.CartanChiral

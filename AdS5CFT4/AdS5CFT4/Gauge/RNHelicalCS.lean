import AdS5CFT4.Gauge.RNHelicalNormalization
/-! Physical spatial helicity from actual real helical plane
potentials A_y=a cos(kx), A_z=−a sin(kx). The original exterior
derivative and oriented E∧f contraction give the 4α E k term.
Amplitude a(t,r) is otherwise arbitrary here; the spatial
helicity sector does not assume a homogeneous fluctuation. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelical
open Real
open AdS5CFT4.Gauge.CartanChiral (Idx Pnt One Two spaceD exterior ePair wedge4)
def helixA(a:ℝ→ℝ→ℝ)(k:ℝ)(P:Pnt)(i:Idx):ℝ:=
  if i=3 then a (P 0) (P 1)*cos (k*P 2)
  else if i=4 then -a (P 0) (P 1)*sin (k*P 2) else 0
theorem cos_jet(k x:ℝ):HasDerivAt (fun t=>cos (k*t)) (-k*sin (k*x)) x:=by
  apply ((hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id' x).const_mul k)).congr_deriv
  simp;ring
theorem sin_jet(k x:ℝ):HasDerivAt (fun t=>sin (k*t)) (k*cos (k*x)) x:=by
  apply ((hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id' x).const_mul k)).congr_deriv
  simp;ring
theorem true_spatial_slots(a:ℝ→ℝ→ℝ)(k:ℝ)(P:Pnt):
    exterior (helixA a k) P 2 3= -k*a (P 0) (P 1)*sin (k*P 2) ∧
    exterior (helixA a k) P 2 4= -k*a (P 0) (P 1)*cos (k*P 2) ∧
    exterior (helixA a k) P 3 4=0:=by
  unfold exterior helixA spaceD
  norm_num [Function.update_apply,deriv_const]
  rw [(cos_jet k (P 2)).deriv,(sin_jet k (P 2)).deriv]
  constructor <;>ring
theorem true_curl_helicity(a:ℝ→ℝ→ℝ)(k:ℝ)(P:Pnt):
    exterior (helixA a k) P 3 4=k*helixA a k P 2 ∧
    -exterior (helixA a k) P 2 4=k*helixA a k P 3 ∧
    exterior (helixA a k) P 2 3=k*helixA a k P 4:=by
  rw [(true_spatial_slots a k P).1,(true_spatial_slots a k P).2.1,(true_spatial_slots a k P).2.2]
  norm_num [helixA]
  constructor <;>ring
theorem true_helix_laplacian(a:ℝ→ℝ→ℝ)(k:ℝ)(P:Pnt)(i:Idx):
    deriv (deriv (fun x=>helixA a k (Function.update P 2 x) i)) (P 2)= -k^2*helixA a k P i:=by
  fin_cases i <;>norm_num [helixA,Function.update_apply,deriv_const]
  · have E:deriv (fun x=>cos (k*x))=fun x=>-k*sin (k*x):=by
      funext x;exact (cos_jet k x).deriv
    rw [E,((sin_jet k (P 2)).const_mul (-k)).deriv]
    ring
  · have E:deriv (fun x=>sin (k*x))=fun x=>k*cos (k*x):=by
      funext x;exact (sin_jet k x).deriv
    rw [E,((cos_jet k (P 2)).const_mul k).deriv]
    ring
def electricForm(E:ℝ):Two:=fun i j=>E*ePair 0 1 i j
/-- The oriented complementary four-form; signs from the omitted
index convert the exterior Maxwell row into its component vector. -/
def dualWedge(F G:Two)(i:Idx):ℝ:=
  if i=0 then wedge4 F G 1 2 3 4 else if i=1 then -wedge4 F G 0 2 3 4
  else if i=2 then wedge4 F G 0 1 3 4 else if i=3 then -wedge4 F G 0 1 2 4
  else wedge4 F G 0 1 2 3
theorem true_electric_wedge(E:ℝ)(a:ℝ→ℝ→ℝ)(k:ℝ)(P:Pnt)(i:Idx):
    dualWedge (electricForm E) (exterior (helixA a k) P) i=E*k*helixA a k P i:=by
  fin_cases i <;>norm_num [dualWedge,wedge4,electricForm,ePair,helixA,
    (true_spatial_slots a k P).1,(true_spatial_slots a k P).2.1,(true_spatial_slots a k P).2.2] <;>ring
def addPerturbation(F G:Two)(ε:ℝ):Two:=fun i j=>F i j+ε*G i j
theorem linear_CS_factor (α E:ℝ)(a:ℝ→ℝ→ℝ)(k:ℝ)(P:Pnt)(i:Idx):
    HasDerivAt (fun ε=>2*α*dualWedge (addPerturbation (electricForm E) (exterior (helixA a k) P) ε)
      (addPerturbation (electricForm E) (exterior (helixA a k) P) ε) i)
      (4*α*E*k*helixA a k P i) 0:=by
  let F:=electricForm E
  let G:=exterior (helixA a k) P
  have A(ε:ℝ):2*α*dualWedge (addPerturbation F G ε) (addPerturbation F G ε) i=
      2*α*dualWedge F F i+ε*(4*α*dualWedge F G i)+ε^2*(2*α*dualWedge G G i):=by
    fin_cases i <;>norm_num [dualWedge,wedge4,addPerturbation] <;>ring
  change HasDerivAt (fun ε=>2*α*dualWedge (addPerturbation F G ε) (addPerturbation F G ε) i) _ 0
  simp_rw [A]
  apply ((((hasDerivAt_id' (0:ℝ)).mul_const (4*α*dualWedge F G i)).const_add _).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const _)).congr_deriv
  norm_num
  change _=4*α*E*k*helixA a k P i
  unfold F G
  rw [true_electric_wedge];ring
#print axioms true_curl_helicity
#print axioms true_electric_wedge
#print axioms linear_CS_factor
end AdS5CFT4.Gauge.RNHelical

import AdS5CFT4.Protected.ScalarBoundaryFlux
import AdS5CFT4.Protected.ContactAllPositions
import AdS5CFT4.Protected.ContactDimensionLift

/-! # Normalized, separated-point AdS₅ contact amplitude
One cubic scalar vertex with coupling g in the convention `g φ₁ φ₂ φ₃` for
labelled legs. There is no automatic IIB harmonic overlap or physical value of
g. The all-position integral in n=4 is independently proved; n=3 is a
second specialization, and the ratio is the actual half-plane angular weight.
The explicit integer (3,3,4) triple has no BF leg and is non-extremal. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact
open Real MeasureTheory Set
def boundaryC (d : ℝ) := (d-1)*(d-2)/π^2
def D5 (d : Data 4) (g : ℝ) (x y w : E4) (Z : Point 4) :=
  g*Z.1^(-(5:ℝ))*K d.a Z.1 (dist Z.2 x^2)*K d.b Z.1 (dist Z.2 y^2)*K d.c Z.1 (dist Z.2 w^2)
def angularShape {n : ℕ} (d : Data n) (x y w : E n) :=
  (dist x y)^(-2*d.p)*(dist y w)^(-2*d.q)*(dist x w)^(-2*d.r)

theorem normalized_three {d : Data 4} (ha : 2<d.a) (hb : 2<d.b) (hc : 2<d.c)
    (g : ℝ) {x y w : E4} (hxy : x≠y) (hyw : y≠w) (hxw : x≠w) :
    Integrable (D5 d g x y w) (halfSpace 4) ∧
    (∫ Z,D5 d g x y w Z ∂(halfSpace 4)) =
      g*boundaryC d.a*boundaryC d.b*boundaryC d.c*contactCoefficient d*angularShape d x y w := by
  let A := g*boundaryC d.a*boundaryC d.b*boundaryC d.c
  have eq : D5 d g x y w =ᵐ[halfSpace 4] fun Z=>A*fullDensity d x y w Z := by
    have hZ : ∀ᵐ Z : Point 4 ∂(halfSpace 4),0<Z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
    filter_upwards [hZ] with Z hz
    rw [D5,actual_kernel hz,actual_kernel hz,actual_kernel hz,fullDensity]
    simp only [div_eq_mul_inv,source_prefactor ha,source_prefactor hb,source_prefactor hc]
    simp only [A,boundaryC,Kraw,scalarBulkKernel]
    norm_num
    ring
  constructor
  · exact ((full_integrable d hxy hyw hxw).const_mul A).congr eq.symm
  · rw [integral_congr_ae eq,integral_const_mul]
    change A*fullIntegral d x y w=_
    rw [contact_three d hxy hyw hxw];unfold angularShape;ring

def lower (d : Data 4) : Data 3 :=
  ⟨d.p,d.q,d.r,d.hp,d.hq,d.hr,by have h:=d.total;norm_num at h ⊢;linarith⟩

/-- Ratios of the two *independently* evaluated finite-position coefficients reproduce
the half-plane polar integral. Both sets of insertions need only share pair distances. -/
theorem coefficient_lift (d : Data 4) :
    contactCoefficient d = Lift.weight (d.a+d.b+d.c-5)*contactCoefficient (lower d) := by
  let s := d.p+d.q+d.r
  have h0 : 2<s := by have h := d.total;norm_num at h;exact h
  have e1 : (d.a+d.b+d.c-5+1)/2=s-2 := by dsimp [s,Data.a,Data.b,Data.c];ring
  have e2 : (d.a+d.b+d.c-5+2)/2=s-3/2 := by dsimp [s,Data.a,Data.b,Data.c];ring
  have πpow : sqrt π*π^(3/2:ℝ)=π^2 := by
    rw [sqrt_eq_rpow,←rpow_add pi_pos,show (1:ℝ)/2+3/2=2 by norm_num,rpow_two]
  have hG : Gamma (s-3/2)≠0 := (Gamma_pos_of_pos (by linarith)).ne'
  let X := Gamma d.p*Gamma d.q*Gamma d.r/(Gamma d.a*Gamma d.b*Gamma d.c)
  have u4 : d.u=s-2 := by unfold Data.u s;norm_num
  have u3 : (lower d).u=s-3/2 := by rfl
  have c4 : contactCoefficient d=(π^2/2*Gamma (s-2))*X := by
    rw [contactCoefficient,u4, show ((4:ℕ):ℝ)/2=2 by norm_num, rpow_two];dsimp only [X];ring
  have c3 : contactCoefficient (lower d)=(π^(3/2:ℝ)/2*Gamma (s-3/2))*X := by
    rw [contactCoefficient,u3];change π^(3/2:ℝ)/2*(Gamma (s-3/2)*Gamma d.p*Gamma d.q*Gamma d.r)/_=_
    dsimp only [X,lower,Data.a,Data.b,Data.c];ring
  rw [c4,c3,Lift.weight,e1,e2,←mul_assoc]
  congr 1
  calc π^2/2*Gamma (s-2)=(sqrt π*π^(3/2:ℝ))/2*Gamma (s-2) := by rw [πpow]
       _=_ := by
         have cancel (a b c g : ℝ) (hg : g≠0) : a*b/2*c=a*c/g*(b/2*g) := by field_simp <;> ring
         exact cancel _ _ _ _ hG

def sample : Data 4 := ⟨1,2,2,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- For a unit cubic vertex and source-normalized kernels the finite-position
coefficient of Δ=(3,3,4) is 1/π⁴, not the raw D-function π²/24. -/
theorem sample_334 (g : ℝ) {x y w : E4} (hxy : x≠y) (hyw : y≠w) (hxw : x≠w) :
    (∫ Z,D5 sample g x y w Z ∂(halfSpace 4)) =
    g/π^4*angularShape sample x y w := by
  have h:= (normalized_three (d:=sample) (by norm_num [sample,Data.a])
    (by norm_num [sample,Data.b]) (by norm_num [sample,Data.c]) g hxy hyw hxw).2
  rw [h]
  have h2 : Gamma 2=1 := by simpa using Gamma_nat_eq_factorial 1
  have h3 : Gamma 3=2 := by simpa using Gamma_nat_eq_factorial 2
  have h4 : Gamma 4=6 := by norm_num [Nat.factorial]
  have A : sample.a=3 := by norm_num [sample,Data.a]
  have B : sample.b=3 := by norm_num [sample,Data.b]
  have D : sample.c=4 := by norm_num [sample,Data.c]
  have U : sample.u=3 := by norm_num [sample,Data.u]
  have V : contactCoefficient sample=π^2/24 := by
    rw [contactCoefficient,U,A,B,D,show sample.p=1 from rfl,show sample.q=2 from rfl,show sample.r=2 from rfl,
      show ((4:ℕ):ℝ)/2=2 by norm_num,rpow_two,Gamma_one,h2,h3,h4];ring
  rw [V,A,B,D]
  have c3 : boundaryC 3=2/π^2 := by unfold boundaryC;ring
  have c4 : boundaryC 4=6/π^2 := by unfold boundaryC;ring
  rw [c3,c4];field_simp [pi_pos.ne'] <;> ring

theorem extremal_forces_boundary {n : ℕ} (d : Data n) : d.a+d.b≠d.c := by
  unfold Data.a Data.b Data.c;linarith [d.hp]

end AdS5CFT4.Protected.Witten.Contact
#print axioms AdS5CFT4.Protected.Witten.Contact.sample_334
#print axioms AdS5CFT4.Protected.Witten.Contact.coefficient_lift

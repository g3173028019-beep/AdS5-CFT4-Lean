import AdS5CFT4.SUSY.BetaTsTNeutral

/-! Count the actual ten-dimensional Killing-spinor initial data
that survive the two internal Lie derivatives. The AdS factor's
full four complex components remain (unlike twisted spatial-circle
holonomy, which required a separate boundary condition). The
previously verified packed solution realizes all such initial
data at the basepoint. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.BetaSUSY
open SpatialTwist IIBSpin
def column(v:V16)(j:SchurKK.Spin):V4:=fun i=>v (i,j)
lemma sK_column(A:M)(v:V16)(j:SchurKK.Spin):
 column (sK A *ᵥ v) j=A *ᵥ column v j:=by
 ext i
 simp [column,sK,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Fintype.sum_prod_type,
   Matrix.one_apply,mul_ite,ite_mul]
def singlet:V4:=basis true true
lemma singlet_first:singlet (Sum.inl 0)=1:=rfl
def liftSeed(a:V4):V16:=tens singlet a
def readSeed(v:V16):V4:=fun j=>v (Sum.inl 0,j)
lemma read_lift(a:V4):readSeed (liftSeed a)=a:=by ext j; simp [readSeed,liftSeed,tens,singlet_first]
def neutralData:Submodule ℝ V16 where
 carrier:={v|sK rel1 *ᵥ v=0 ∧ sK rel2 *ᵥ v=0}
 zero_mem':=by simp
 add_mem':=by
  intro x y hx hy
  change sK rel1 *ᵥ x=0 ∧ sK rel2 *ᵥ x=0 at hx
  change sK rel1 *ᵥ y=0 ∧ sK rel2 *ᵥ y=0 at hy
  change sK rel1 *ᵥ (x+y)=0 ∧ sK rel2 *ᵥ (x+y)=0
  simp [Matrix.mulVec_add,hx,hy]
 smul_mem':=by
  intro c x hx
  change sK rel1 *ᵥ x=0 ∧ sK rel2 *ᵥ x=0 at hx
  change sK rel1 *ᵥ (c • x)=0 ∧ sK rel2 *ᵥ (c • x)=0
  simp [Matrix.mulVec_smul,hx]

theorem neutralData_exact(v:V16):v∈neutralData↔v=liftSeed (readSeed v):=by
 constructor
 · intro h
   change sK rel1 *ᵥ v=0 ∧ sK rel2 *ᵥ v=0 at h
   have H(j:SchurKK.Spin):neutral (column v j):=by
    constructor
    · rw [←sK_column,h.1];rfl
    · rw [←sK_column,h.2];rfl
   ext p
   rcases p with ⟨i,j⟩
   obtain ⟨c,E⟩:∃c:ℂ,column v j=c • singlet:=(neutral_iff _).mp (H j)
   have P:=congrFun E (Sum.inl 0)
   simp [column,singlet_first] at P
   have Q:=congrFun E i
   change v (i,j)=singlet i*v (Sum.inl 0,j)
   simpa [column,P,mul_comm] using Q
 · intro h
   have E:neutral singlet:=(neutral_iff _).mpr ⟨1,by simp [singlet]⟩
   change sK rel1 *ᵥ v=0 ∧ sK rel2 *ᵥ v=0
   rw [h]
   change sK rel1 *ᵥ tens singlet (readSeed v)=0 ∧ sK rel2 *ᵥ tens singlet (readSeed v)=0
   have Z:tens 0 (readSeed v)=0:=by ext p; simp [tens]
   rw [sK_tensor,sK_tensor,E.1,E.2,Z]
   exact ⟨rfl,rfl⟩

def neutralEquiv:V4≃ₗ[ℝ]neutralData where
 toFun a:=⟨liftSeed a,(neutralData_exact _).mpr (by rw [read_lift])⟩
 invFun v:=readSeed v.val
 left_inv:=read_lift
 right_inv v:=Subtype.ext ((neutralData_exact v.val).mp v.property).symm
 map_add' a b:=by apply Subtype.ext; ext p; simp [liftSeed,tens,Pi.add_apply,mul_add]
 map_smul' c a:=by
  apply Subtype.ext; ext p; simp [liftSeed,tens,Pi.smul_apply,Complex.real_smul];ring
theorem neutral_real_dim:Module.finrank ℝ neutralData=8:=by
 rw [←LinearEquiv.finrank_eq neutralEquiv,Module.finrank_pi_fintype]
 norm_num [Complex.finrank_real_complex,Fintype.card_sum]
theorem actual_basepoint(a:V4):packed (liftSeed a) 0 1=left (liftSeed a):=packed_base _
theorem actual_neutral_initial(a b:V4)(h:packed (liftSeed a) 0 1=packed (liftSeed b) 0 1):a=b:=by
 have E:=all_initial h
 have F:=congrArg readSeed E
 simpa only [read_lift] using F
#print axioms neutralData_exact
#print axioms neutral_real_dim
#print axioms actual_neutral_initial
end AdS5CFT4.SUSY.BetaSUSY

import AdS5CFT4.SUSY.BMNMatrixCartanData
/-! Genuine arbitrary-rank first exterior coefficient
readout at the commuting Cartan point. The readout kills all
images of the full classical Q, including every possible
f-dependent preimage, before imposing the trace constraints. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Finset
open scoped Classical BigOperators

def aug (N:ℕ):E N→ₐ[R N]R N:=ExteriorAlgebra.lift (R N) ⟨0,by intro v;simp⟩
def probe (N:ℕ):E N→ₗ[R N]E N:=CliffordAlgebra.contractLeft (probeCov N)
def read0 (N:ℕ) (e:E N):ℂ:=ev N (aug N e)
def read1 (N:ℕ) (e:E N):ℂ:=read0 N (probe N e)
lemma aug_ι (N:ℕ) (v:Odd N):aug N (ExteriorAlgebra.ι (R N) v)=0:=by simp [aug]
lemma read0_wedge (N:ℕ) (v:Odd N) (e:E N):read0 N (ExteriorAlgebra.ι (R N) v*e)=0:=by
  rw [read0,map_mul,aug_ι,zero_mul,map_zero]
lemma read0_smul (N:ℕ) (r:R N) (e:E N):read0 N (r • e)=ev N r*read0 N e:=by simp [read0,smul_eq_mul]
lemma read0_add (N:ℕ) (e z:E N):read0 N (e+z)=read0 N e+read0 N z:=by simp [read0]
lemma read0_neg (N:ℕ) (e:E N):read0 N (-e)=-read0 N e:=by simp [read0]
lemma read0_zero (N:ℕ):read0 N 0=0:=by simp [read0]

theorem read0_K (N:ℕ) (e:E N):read0 N (BMNGeneric.K (qcov N) e)=0 := by
  induction e using CliffordAlgebra.left_induction with
  | algebraMap r=>
    change read0 N (CliffordAlgebra.contractLeft (qcov N) (algebraMap (R N) (E N) r))=0
    rw [CliffordAlgebra.contractLeft_algebraMap,read0_zero]
  | add e z he hz=>rw [map_add,read0_add,he,hz,add_zero]
  | ι_mul e v he=>
    change read0 N (CliffordAlgebra.contractLeft (qcov N) (ExteriorAlgebra.ι (R N) v*e))=0
    rw [CliffordAlgebra.contractLeft_ι_mul,sub_eq_add_neg,read0_add,read0_neg,
      read0_smul,read0_wedge,ev_cov_zero,zero_mul,neg_zero,add_zero]
theorem read1_K (N:ℕ) (e:E N):read1 N (BMNGeneric.K (qcov N) e)=0 := by
  change read0 N (CliffordAlgebra.contractLeft (probeCov N) (CliffordAlgebra.contractLeft (qcov N) e))=0
  rw [CliffordAlgebra.contractLeft_comm,read0_neg]
  change -read0 N (BMNGeneric.K (qcov N) (probe N e))=0
  rw [read0_K,neg_zero]

lemma probe_wedge (N:ℕ) (v:Odd N) (e:E N):
    probe N (ExteriorAlgebra.ι (R N) v*e)=probeCov N v • e-ExteriorAlgebra.ι (R N) v*probe N e:=
  CliffordAlgebra.contractLeft_ι_mul _ _ _
theorem read1_W (N:ℕ) (c:Ix N) (e:E N):read1 N (BMNGeneric.W (fvec N c) e)=0:=by
  change read0 N (probe N (ExteriorAlgebra.ι (R N) (fvec N c)*e))=0
  rw [probe_wedge,sub_eq_add_neg,read0_add,read0_neg,read0_smul,read0_wedge,
    ev_fCoeff_probe_zero,zero_mul,neg_zero,add_zero]

def marker (N:ℕ):A N→+ℂ where
  toFun a:=read1 N (a 0)
  map_zero':=by simp [read1,read0]
  map_add' a b:=by simp [read1,read0,Finsupp.add_apply,map_add]
lemma marker_smul (N:ℕ) (r:R N) (a:A N):marker N (r • a)=ev N r*marker N a:=by
  change read0 N (probe N ((r • a) 0))=_
  rw [Finsupp.smul_apply,map_smul,read0_smul]
  rfl
lemma marker_single_K (N:ℕ) (t:BMNGeneric.Exp (Ix N)) (e:E N):
    marker N (Finsupp.single t (BMNGeneric.K (qcov N) e))=0 := by
  by_cases H:t=0
  · subst t;change read1 N ((Finsupp.single 0 (BMNGeneric.K (qcov N) e)) 0)=0
    rw [Finsupp.single_eq_same,read1_K]
  · change read1 N ((Finsupp.single t (BMNGeneric.K (qcov N) e)) 0)=0
    simp [Finsupp.single_eq_of_ne (Ne.symm H),read1,read0]
lemma marker_single_W (N:ℕ) (c:Ix N) (t:BMNGeneric.Exp (Ix N)) (e:E N):
    marker N (Finsupp.single t (BMNGeneric.W (fvec N c) e))=0 := by
  by_cases H:t=0
  · subst t;change read1 N ((Finsupp.single 0 (BMNGeneric.W (fvec N c) e)) 0)=0
    rw [Finsupp.single_eq_same,read1_W]
  · change read1 N ((Finsupp.single t (BMNGeneric.W (fvec N c) e)) 0)=0
    simp [Finsupp.single_eq_of_ne (Ne.symm H),read1,read0]

theorem marker_exact (N:ℕ) (a:A N):marker N (Q N a)=0:=by
  induction a using Finsupp.induction_linear with
  | zero=>simp
  | add a b ha hb=>rw [map_add,map_add,ha,hb,add_zero]
  | single t e =>
    rw [Q,BMNGeneric.Q_read,map_add,marker_single_K,map_sum,zero_add]
    apply sum_eq_zero
    intro c _
    rw [marker_smul,marker_single_W,mul_zero]

#print axioms marker_exact
end AdS5CFT4.SUSY.BMNMatrix

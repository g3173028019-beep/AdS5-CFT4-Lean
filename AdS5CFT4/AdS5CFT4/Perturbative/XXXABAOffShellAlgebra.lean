import AdS5CFT4.Perturbative.XXXABAComponent
import Mathlib.Data.Finset.NoncommProd

/-! Products over arbitrary finite sets of distinct rapidities use
the actual unconditional B-operator commutation, so no ordering or
formal root product is imposed. Two independent exchange histories
for a selected unwanted rapidity combine via a scalar identity
proved from the rational RTT coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.ABA
open Matrix Finset
open scoped BigOperators Function
set_option backward.isDefEq.respectTransparency false
abbrev M(n:ℕ):=Matrix (Row n) (Row n) ℂ

def σ(c:Bool):ℂ:=if c then 1 else -1
def diagOp(c:Bool)(u:ℂ)(n:ℕ):M n:=if c then dOp u n else aOp u n
def fc(c:Bool)(u v:ℂ):ℂ:=fPlus (σ c) (u-v)
def gc(c:Bool)(u v:ℂ):ℂ:=gPlus (σ c) (u-v)

theorem diag_exchange(c:Bool){u v:ℂ}(H:u≠v)(n:ℕ):
    diagOp c u n*bOp v n=fc c u v • (bOp v n*diagOp c u n)
      +gc c u v • (bOp u n*diagOp c v n):=by
  cases c
  · simpa [diagOp,fc,gc,σ] using actual_AB H n
  · simpa [diagOp,fc,gc,σ] using actual_DB H n

def bProd(n:ℕ)(s:Finset ℂ):M n:=
    s.noncommProd (fun v=>bOp v n) (fun x _ y _ _=>actual_B_commute x y n)
def fProd(c:Bool)(u:ℂ)(s:Finset ℂ):ℂ:=∏ v∈s,fc c u v

@[simp] theorem bProd_empty(n:ℕ):bProd n ∅=1:=by unfold bProd; exact Finset.noncommProd_empty _ _
@[simp] theorem fProd_empty(c:Bool)(u:ℂ):fProd c u ∅=1:=by simp [fProd]
theorem bProd_insert(n:ℕ){v:ℂ}{s:Finset ℂ}(V:v∉s):
    bProd n (insert v s)=bOp v n*bProd n s:=by
  unfold bProd
  exact Finset.noncommProd_insert_of_notMem s v _ _ V
theorem fProd_insert(c:Bool)(u:ℂ){v:ℂ}{s:Finset ℂ}(V:v∉s):
    fProd c u (insert v s)=fc c u v*fProd c u s:=by
  simp [fProd,Finset.prod_insert V]

def offTerm(c:Bool)(n:ℕ)(u:ℂ)(s:Finset ℂ)(v:ℂ):M n:=
    (gc c u v*fProd c v (s.erase v)) • (bOp u n*bProd n (s.erase v)*diagOp c v n)

theorem true_exchange_factor(c:Bool){u v w:ℂ}(UV:u≠v)(UW:u≠w)(VW:v≠w):
    fc c u v*gc c u w+gc c u v*gc c v w=gc c u w*fc c w v:=by
  unfold fc gc fPlus gPlus
  field_simp [sub_ne_zero.mpr UV,sub_ne_zero.mpr UW,sub_ne_zero.mpr VW,sub_ne_zero.mpr VW.symm]
  <;>ring

theorem wanted_join(c:Bool)(n:ℕ)(u:ℂ){v:ℂ}{s:Finset ℂ}(V:v∉s):
    fc c u v • (bOp v n*(fProd c u s • (bProd n s*diagOp c u n)))=
      fProd c u (insert v s) • (bProd n (insert v s)*diagOp c u n):=by
  rw [fProd_insert c u V,bProd_insert n V,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]

theorem head_join(c:Bool)(n:ℕ)(u:ℂ){v:ℂ}{s:Finset ℂ}(V:v∉s):
    gc c u v • (bOp u n*(fProd c v s • (bProd n s*diagOp c v n)))=
      offTerm c n u (insert v s) v:=by
  unfold offTerm
  rw [erase_insert V,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]

theorem actual_unwanted_join(c:Bool)(n:ℕ){u v w:ℂ}{s:Finset ℂ}
    (V:v∉s)(W:w∈s)(UV:u≠v)(UW:u≠w):
    fc c u v • (bOp v n*offTerm c n u s w)+gc c u v • (bOp u n*offTerm c n v s w)=
      offTerm c n u (insert v s) w:=by
  have VW:v≠w:=fun E=>V (E ▸ W)
  have V':v∉s.erase w:=fun E=>V (mem_of_mem_erase E)
  unfold offTerm
  rw [erase_insert_of_ne VW,fProd_insert c w V',bProd_insert n V']
  simp only [Matrix.mul_smul,smul_smul,←Matrix.mul_assoc]
  rw [actual_B_commute v u n,←add_smul]
  congr 1
  calc
    _=(fc c u v*gc c u w+gc c u v*gc c v w)*fProd c w (s.erase w):=by ring
    _=_:=by rw [true_exchange_factor c UV UW VW];ring

#print axioms bProd_insert
#print axioms true_exchange_factor
#print axioms actual_unwanted_join
end AdS5CFT4.Perturbative.XXX.ABA

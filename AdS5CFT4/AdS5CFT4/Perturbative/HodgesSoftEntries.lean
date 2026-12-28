import AdS5CFT4.Perturbative.HodgesSoftReference
import AdS5CFT4.Perturbative.MHVSoftDenominator

/-! Literal Hodges MHV gravitational matrix (1204.1930,
Eqs. 2–6), retaining the actual reference-spinor weights
and excluding the i=j term in the diagonal sum. Derive its
soft behavior from true spinor insertion/recoil, not a
prescribed asymptotic determinant or assumed soft theorem.
The Hodges amplitude representation is the physical input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HodgesSoft
open Matrix Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual MHVSoft
open scoped BigOperators
variable {n:ℕ}

structure Data(n:ℕ) where
  u:Fin n→Weyl
  v:Fin n→Weyl
  s:Weyl
  t:Weyl
  x:Weyl
  y:Weyl
  l:Fin n
  r:Fin n
  LR:angle (u l) (u r)≠0
  hardAngle:∀i j,i≠j→angle (u i) (u j)≠0
  softR:∀i,angle (u i) s≠0
  softL:∀i,angle s (u i)≠0
  hardWeight:∀i,refWeight (u i) x y≠0
  softWeightNe:refWeight s x y≠0

def dotted(d:Data n)(ε:ℂ):Fin n→Weyl:=hardDotted d.u d.v d.s d.t d.l d.r ε
def fullU(d:Data n)(ε:ℂ):Fin (n+1)→Weyl:=softU d.u d.s ε
def fullV(d:Data n)(ε:ℂ):Fin (n+1)→Weyl:=fullDotted d.u d.v d.s d.t d.l d.r ε
def ratioR(d:Data n)(ε:ℂ)(i:Fin n):ℂ:=angle (dotted d ε i) d.t/angle (d.u i) d.s
def ratioL(d:Data n)(ε:ℂ)(i:Fin n):ℂ:=angle d.t (dotted d ε i)/angle d.s (d.u i)
def diagSoft(d:Data n)(ε:ℂ):ℂ:= -softWeight d.u (dotted d ε) d.s d.t d.x d.y

def hodgesEntry {k:ℕ}(u v:Fin k→Weyl)(x y:Weyl)(i j:Fin k):ℂ:=
  if i=j then -(∑p:Fin k,if p=i then 0 else
    angle (v i) (v p)/angle (u i) (u p)*refWeight (u p) x y/refWeight (u i) x y)
  else angle (v i) (v j)/angle (u i) (u j)

def hardEntry(d:Data n)(ε:ℂ)(i j:Fin n):ℂ:=hodgesEntry d.u (dotted d ε) d.x d.y i j
def fullEntry(d:Data n)(ε:ℂ)(i j:Fin (n+1)):ℂ:=hodgesEntry (fullU d ε) (fullV d ε) d.x d.y i j

theorem u_hard(d:Data n)(ε:ℂ)(i:Fin n):fullU d ε i.castSucc=d.u i:=softU_hard _ _ _ _
theorem u_soft(d:Data n)(ε:ℂ):fullU d ε (Fin.last n)=softSpinor ε d.s:=softU_last _ _ _
theorem v_hard(d:Data n)(ε:ℂ)(i:Fin n):fullV d ε i.castSucc=dotted d ε i:=append_hard _ _ _
theorem v_soft(d:Data n)(ε:ℂ):fullV d ε (Fin.last n)=d.t:=append_soft _ _
theorem ref_scaled(u x y:Weyl)(ε:ℂ):
    refWeight (softSpinor ε u) x y=ε^2*refWeight u x y:=by
  unfold refWeight
  rw [angle_softR,angle_softR]
  ring

theorem actual_mixed_R(d:Data n)(ε:ℂ)(E:ε≠0)(i:Fin n):
    fullEntry d ε i.castSucc (Fin.last n)=ratioR d ε i/ε:=by
  have N:i.castSucc≠Fin.last n:=by
    intro H
    have A:=congrArg Fin.val H
    change i.val=n at A
    omega
  simp only [fullEntry,hodgesEntry,N,if_false,v_hard,v_soft,u_hard,u_soft,angle_softL,ratioR]
  field_simp [E,d.softR i]

theorem actual_mixed_L(d:Data n)(ε:ℂ)(E:ε≠0)(i:Fin n):
    fullEntry d ε (Fin.last n) i.castSucc=ratioL d ε i/ε:=by
  have N:i.castSucc≠Fin.last n:=by
    intro H
    have A:=congrArg Fin.val H
    change i.val=n at A
    omega
  simp only [fullEntry,hodgesEntry,Ne.symm N,if_false,v_hard,v_soft,u_hard,u_soft,angle_softR,ratioL]
  field_simp [E,d.softL i]

theorem actual_hard_hard(d:Data n)(ε:ℂ)(E:ε≠0)(i j:Fin n):
    fullEntry d ε i.castSucc j.castSucc=hardEntry d ε i j-
      (if i=j then ε*ratioR d ε i*refWeight d.s d.x d.y/refWeight (d.u i) d.x d.y else 0):=by
  by_cases H:i=j
  · subst j
    simp only [fullEntry,hardEntry,hodgesEntry,if_true]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_inj,v_hard,u_hard]
    have N:Fin.last n≠i.castSucc:=by
      intro W;have A:=congrArg Fin.val W;change n=i.val at A;omega
    simp only [N,if_false,v_soft,u_soft,angle_softL,ref_scaled,ratioR]
    have A:angle (dotted d ε i) d.t/(ε*angle (d.u i) d.s)*
       (ε^2*refWeight d.s d.x d.y)/refWeight (d.u i) d.x d.y =
       ε*(angle (dotted d ε i) d.t/angle (d.u i) d.s)*refWeight d.s d.x d.y/refWeight (d.u i) d.x d.y:=by
       field_simp [E,d.softR i,d.hardWeight i]
       <;>ring
    rw [A]
    ring
  · have N:i.castSucc≠j.castSucc:=fun h=>H (Fin.castSucc_injective _ h)
    simp [fullEntry,hardEntry,hodgesEntry,N,H,v_hard,u_hard]

theorem soft_ratio_scale(A B W C ε:ℂ):
    A/(ε*B)*W/(ε^2*C)=(A/B*W/C)/ε^3:=by
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_pow]
  ring

theorem soft_sum_scale(A B W:Fin n→ℂ)(C ε:ℂ):
    (∑j:Fin n,A j/(ε*B j)*W j/(ε^2*C))=
      (∑j:Fin n,A j/B j*W j/C)/ε^3:=by
  calc
    _ = ∑ j:Fin n,(A j/B j*W j/C)/ε^3 :=
      sum_congr rfl (fun j _=>soft_ratio_scale (A j) (B j) (W j) C ε)
    _ = _ := by simp only [div_eq_mul_inv,sum_mul]

theorem actual_soft_soft(d:Data n)(ε:ℂ)(E:ε≠0):
    fullEntry d ε (Fin.last n) (Fin.last n)=diagSoft d ε/ε^3:=by
  simp only [fullEntry,hodgesEntry,if_true]
  rw [Fin.sum_univ_castSucc]
  have N(i:Fin n):i.castSucc≠Fin.last n:=by
    intro W;have A:=congrArg Fin.val W;change i.val=n at A;omega
  simp only [N,if_false,u_hard,v_hard,u_soft,v_soft,angle_softR,ref_scaled,ite_true,add_zero,diagSoft,softWeight]
  rw [soft_sum_scale,neg_div]

#print axioms actual_hard_hard
#print axioms actual_soft_soft
end AdS5CFT4.Perturbative.HodgesSoft

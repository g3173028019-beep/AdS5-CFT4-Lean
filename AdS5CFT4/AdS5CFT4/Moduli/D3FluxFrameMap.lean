import AdS5CFT4.Moduli.D3FluxChart
import AdS5CFT4.Moduli.D3IIBBackground
import Mathlib.Data.Finset.Sort

/-! The differential five-form whose Bianchi identity was checked is
literally the five-form whose 252 frame components were used in the
Hodge and Einstein equations. Evaluate on every increasing basis tuple;
mixed minors vanish by an actual zero row. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.RR
open Finset Matrix BigOperators
set_option maxRecDepth 5000
def ordered (J:Sub 5) := J.1.orderEmbOfFin J.2
def rows (b:Bool) (i:IX) : FChart := fun k↦if i.val=(if b then 5 else 0)+k.val then 1 else 0
def minorM (b:Bool) (J:Sub 5):Matrix (Fin 5) (Fin 5) ℝ := of fun i↦rows b (ordered J i)
def target (b:Bool):Sub 5 := if b then S5 else A5
theorem targets_num (b:Bool) (i:Fin 5) : (ordered (target b) i).val=(if b then 5 else 0)+i.val :=
  by
    let f:Fin 5→IX := fun k↦⟨(if b then 5 else 0)+k.val,by cases b <;> simp <;> omega⟩
    have belongs:∀k,f k∈(target b).1 := by
      cases b <;> intro k <;> simp [f,target,S5,A5,sSet,aSet] <;> omega
    have ord:StrictMono f := by intro k j h; simp only [f,Fin.mk_lt_mk,add_lt_add_iff_left]; exact h
    have e:=Finset.orderEmbOfFin_unique (target b).2 belongs ord
    exact congrArg Fin.val (congrFun e.symm i)
theorem in_target (b:Bool) (i:IX) :
    i∈(target b).1 ↔ ∃k:Fin 5,i.val=(if b then 5 else 0)+k.val :=
  (show ∀b:Bool,∀i:IX,i∈(target b).1 ↔ ∃k:Fin 5,i.val=(if b then 5 else 0)+k.val by decide) b i

theorem minor_det (b:Bool) (J:Sub 5) : (minorM b J).det=volumeGen (target b) J := by
  by_cases eq:J=target b
  · subst J
    have mat: minorM b (target b)=1 := by
      ext i j; simp [minorM,rows,targets_num,Matrix.one_apply,Fin.ext_iff]
    simp [mat,volumeGen]
  · have fail : ¬ J.1 ⊆ (target b).1 := by
      intro h; apply eq; exact Subtype.ext (eq_of_subset_of_card_le h (by simp [J.2,(target b).2]))
    obtain ⟨l,hl,ne⟩:=not_subset.mp fail
    let m:=((J.1.orderIsoOfFin J.2).symm ⟨l,hl⟩)
    have em : ordered J m=l := congrArg Subtype.val ((J.1.orderIsoOfFin J.2).apply_symm_apply ⟨l,hl⟩)
    have zr (j:Fin 5) : minorM b J m j=0 := by
      change (if (ordered J m).val=_ then (1:ℝ) else 0)=0
      rw [em,if_neg (fun e↦ne ((in_target b l).mpr ⟨j,e⟩))]
    simp [det_eq_zero_of_row_eq_zero m zr,volumeGen,eq]

def chartVector (a s:ℝ) (i:IX):PChart := (a • rows false i,s • rows true i)
theorem vol_det (v:Fin 5→FChart) : volCoord v=(Matrix.of (fun k j↦v k j)).det := rfl
theorem sector_eval (b:Bool) (a s:ℝ) (d:FChart→ℝ) (q:PChart) (J:Sub 5) :
    sector (if b then angularProj else bulkProj) d q (fun k↦chartVector a s (ordered J k))=
      (if b then d q.2*s^5 else d q.1*a^5)*volumeGen (target b) J := by
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · simp only [sector,ContinuousAlternatingMap.smul_apply,smul_eq_mul,ContinuousAlternatingMap.compContinuousLinearMap_apply,vol_det]
    change d q.1*(a • minorM false J).det=_
    rw [det_smul,Fintype.card_fin,minor_det]; ring
  · simp only [sector,ContinuousAlternatingMap.smul_apply,smul_eq_mul,ContinuousAlternatingMap.compContinuousLinearMap_apply,vol_det]
    change d q.2*(s • minorM true J).det=_
    rw [det_smul,Fintype.card_fin,minor_det]; ring

theorem same_F5 {L:ℝ} (hL:0<L) (q:PChart) (hz:0<q.1 4) (f:ℝ) (J:Sub 5) :
    localF5 f (adsDensity L) (stereographicDensity L) q
      (fun k↦chartVector (q.1 4/L) (den q.2/(2*L)) (ordered J k))=F5 f J := by
  let a:=q.1 4/L; let s:=den q.2/(2*L)
  have A:=sector_eval false a s (adsDensity L) q J
  have S:=sector_eval true a s (stereographicDensity L) q J
  change f*(sector angularProj _ q _+(-1)*sector bulkProj _ q _)=_
  simp only [Bool.false_eq_true,ite_false,ite_true,target] at A S
  rw [S,A]
  have da:adsDensity L q.1*a^5=1 := by dsimp [adsDensity,a]; field_simp
  have db:stereographicDensity L q.2*s^5=1 := by
    have nz:=den_pos q.2
    change ((2*L)/(1+∑i,(q.2 i)^2))^5*(den q.2/(2*L))^5=1
    have de:1+∑i,(q.2 i)^2=den q.2 := by simp [den,δdot,sq]
    rw [de]; field_simp
  rw [da,db]; simp [F5,sub_eq_add_neg]

#print axioms same_F5
end AdS5CFT4.Moduli.IIB.RR

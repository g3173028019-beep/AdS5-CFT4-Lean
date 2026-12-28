import AdS5CFT4.Gauge.VectorSourceOperator
import AdS5CFT4.Gauge.VectorSourceSingular

/-! # The source/current matching determinant, without an assumed QNM-pole dictionary

q is the regular part of the horizon charge; j is the physical UV source.
Resolving all regular radial derivatives by the genuine Banach inverse leaves
one independent horizon equation A q+B j=0. The UV finite-part response is
also obtained by evaluation of this same radial solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorSource
open Real Set Filter VectorShear
open scoped Topology
abbrev Cend := S→L[ℝ] S

def ut (l p : ℝ) := coulomb l p (Ktwo (p•(1:S)))
def vt (l p : ℝ) := coulomb l p (Ktwo (sourceR l p))
def slope (l p q j : ℝ) : S := q•ut l p+j•vt l p
def qReg (q : ℝ) (W : S) : S := q•(1:S)+T W
def force (l p q j : ℝ) (W : S) : S := l•W+p•qReg q W+j•sourceR l p
def hA (l p : ℝ) := l+mass (l•ut l p+p•qReg 1 (ut l p))
def hB (l p : ℝ) := mass (l•vt l p+p•qReg 0 (vt l p)+sourceR l p)
def outA (l p : ℝ) := qReg 1 (ut l p) zero
def outB (l p : ℝ) := qReg 0 (vt l p) zero

theorem mass_match (l p q j : ℝ) :
    l*q+mass (force l p q j (slope l p q j))=q*hA l p+j*hB l p := by
  have h : force l p q j (slope l p q j)=q•(l•ut l p+p•qReg 1 (ut l p))+
      j•(l•vt l p+p•qReg 0 (vt l p)+sourceR l p) := by
    simp only [force,slope,qReg,map_add,map_smul,one_smul,zero_smul,zero_add]; module
  rw [h,map_add,map_smul,map_smul]; unfold hA hB; simp only [smul_eq_mul];ring

theorem out_match (l p q j : ℝ) :
    qReg q (slope l p q j) zero=q*outA l p+j*outB l p := by
  unfold qReg slope outA outB qReg; simp; ring

theorem slope_equation {l p : ℝ} (good : inverseGood l p) (q j : ℝ) :
    slope l p q j=core (l•slope l p q j) (force l p q j (slope l p q j)) := by
  have u := coulomb_exact good (Ktwo (p•(1:S)))
  have v := coulomb_exact good (Ktwo (sourceR l p))
  change ut l p-LOp l p (ut l p)=_ at u
  change vt l p-LOp l p (vt l p)=_ at v
  have e : slope l p q j - LOp l p (slope l p q j)=q•Ktwo (p•(1:S))+j•Ktwo (sourceR l p) := by
    rw [←u,←v];simp only [slope,map_add,map_smul]; module
  have h := eq_add_of_sub_eq e
  rw [core_decomp,force,qReg]
  change _=Kone (l•slope l p q j)+Ktwo ((l•slope l p q j+p•(q•(1:S)+T (slope l p q j)))+j•sourceR l p)
  change slope l p q j=q•Ktwo (p•(1:S))+j•Ktwo (sourceR l p)+(l•(Kone (slope l p q j)+Ktwo (slope l p q j))+p•Ktwo (T (slope l p q j))) at h
  simp only [map_add,map_smul] at h ⊢
  calc
    _ = _ := h
    _ = _ := by module

private theorem inv_unique {l p : ℝ} (good : inverseGood l p) (Y W : S)
    (h : W-LOp l p W=Y) : W=coulomb l p Y := by
  have a := (Units.oneSub (LOp l p) good).inv_mul
  have b : (coulomb l p*(1-LOp l p):Cend)=1 := by
    rw [coulomb,NormedRing.inverse_one_sub (LOp l p) good]; exact a
  have f := congrArg (fun V : Cend=>V W) b
  change coulomb l p (W-LOp l p W)=W at f
  rw [h] at f; exact f.symm

theorem eigen_match {p : ℝ} (small : |p|<1/64) (good : inverseGood (rate p small) p) :
    ut (rate p small) p=branch p small ∧ hA (rate p small) p=0 ∧ 3/4≤outA (rate p small) p := by
  let l := rate p small; let W := branch p small
  have fx := (branch_fixed p small).symm
  change W=core (l•W) (l•W+p•Q W) at fx
  have qr : Q W=(1:S)+T W := by change Q W=1+(Q W-1);abel
  rw [core_decomp,qr] at fx
  simp only [map_smul,map_add] at fx
  have un : ut l p=W := by
    symm; apply inv_unique good
    change W-(l•(Kone W+Ktwo W)+p•Ktwo (T W))=Ktwo (p•(1:S))
    rw [map_smul]; linear_combination (norm:=module) fx
  refine ⟨un,?_,?_⟩
  · change l+mass (l•ut l p+p•qReg 1 (ut l p))=0
    rw [un,qReg,one_smul,←qr,map_add,map_smul,map_smul]
    have d := denom_lo (branch_good p small)
    have nn : denom W≠0 := by change 3/4≤denom W at d;linarith
    change eig p W+(eig p W*M 3 W+p*M 3 (Q W))=0
    unfold eig num;field_simp [nn];unfold denom;ring
  · change 3/4≤qReg 1 (ut l p) zero;rw [un,qReg,one_smul,←qr,Q_integral]
    exact (mode_endpoints small).2.2.2

#print axioms mass_match
#print axioms slope_equation
#print axioms eigen_match
end AdS5CFT4.Gauge.VectorSource

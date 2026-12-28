import AdS5CFT4.Gauge.MagneticBTZGeometry

/-! # Full product connection and covariant electromagnetic stress in five dimensions
No three-dimensional Einstein equation is imposed in the transverse plane:
Ricci, the anisotropic magnetic Maxwell stress and its trace are contracted
in the complete five-dimensional space; they determine the transverse size. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticBTZ
open Matrix
open scoped BigOperators
abbrev P:=Fin 2
abbrev I:=J⊕P
def met (ℓ H W r:ℝ):I→I→ℝ
  | .inl i,.inl j=>g ℓ H r i j | .inr i,.inr j=>if i=j then W else 0 | _,_=>0
def inv (ℓ H W r:ℝ):I→I→ℝ
  | .inl i,.inl j=>gi ℓ H r i j | .inr i,.inr j=>if i=j then 1/W else 0 | _,_=>0
def dx5 (i:I) (u:ℝ→ℝ) (r:ℝ):=match i with | .inl a=>dx a u r | .inr _=>0
def conn5 (ℓ H W r:ℝ) (k i j:I):=∑q:I,inv ℓ H W r k q/2*
  (dx5 i (fun t=>met ℓ H W t q j) r+dx5 j (fun t=>met ℓ H W t q i) r-dx5 q (fun t=>met ℓ H W t i j) r)
def extC (T:J→J→J→ℝ):I→I→I→ℝ | .inl a,.inl b,.inl c=>T a b c | _,_,_=>0
def ric5 (ℓ H W r:ℝ) (i j:I):=∑k:I,(dx5 k (fun t=>conn5 ℓ H W t k i j) r-dx5 j (fun t=>conn5 ℓ H W t k i k) r+
  ∑l:I,(conn5 ℓ H W r k k l*conn5 ℓ H W r l i j-conn5 ℓ H W r k j l*conn5 ℓ H W r l k i))
def extR (T:J→J→ℝ):I→I→ℝ | .inl i,.inl j=>T i j | _,_=>0
private theorem dc (i:J) (k r:ℝ):dx i (fun _=>k) r=0:=by simp [dx]
theorem conn_product (ℓ H W r:ℝ) (k i j:I):
    conn5 ℓ H W r k i j=extC (C ℓ H r) k i j:=by
  cases k <;> cases i <;> cases j <;> simp [conn5,C,extC,dx5,dc,inv,met,Fintype.sum_sum_type]
theorem ricci_product (ℓ H W r:ℝ) (i j:I):ric5 ℓ H W r i j=extR (ric ℓ H r) i j:=by
  unfold ric5;simp_rw [conn_product]
  cases i <;> cases j <;>simp [extR,extC,dx5,dc,ric,Fintype.sum_sum_type]
def magnetic (B:ℝ):I→I→ℝ | .inr i,.inr j=>(!![0,B;-B,0]:Matrix P P ℝ) i j | _,_=>0
def raiseF (ℓ H W r B:ℝ) (i j:I):=∑k:I,∑n:I,inv ℓ H W r i k*inv ℓ H W r j n*magnetic B k n
def contraction (ℓ H W r B:ℝ):=∑i:I,∑j:I,magnetic B i j*raiseF ℓ H W r B i j
def source5 (ℓ H W r B:ℝ) (i j:I):=
  ((∑k:I,∑n:I,magnetic B i k*inv ℓ H W r k n*magnetic B j n)-
     met ℓ H W r i j*contraction ℓ H W r B/6)/2
theorem raised_magnetic (ℓ H W r B:ℝ) (i j:I):raiseF ℓ H W r B i j=magnetic B i j/W^2:=by
  cases i with
  | inl i=>cases j <;>simp [raiseF,magnetic,inv,Fintype.sum_sum_type]
  | inr i=>cases j with
    | inl j=>simp [raiseF,magnetic,inv,Fintype.sum_sum_type]
    | inr j=>fin_cases i <;>fin_cases j <;>norm_num [raiseF,magnetic,inv,Fintype.sum_sum_type,Fin.sum_univ_two] <;>ring
theorem normF (ℓ H W r B:ℝ):contraction ℓ H W r B=2*(B/W)^2:=by
  unfold contraction;simp_rw [raised_magnetic]
  simp [magnetic,Fintype.sum_sum_type,Fin.sum_univ_two];ring
def matter (W B:ℝ) (i:I):=match i with | .inl _=> -(B/W)^2/6 | .inr _=>(B/W)^2/3
theorem sourced (ℓ H W r B:ℝ) (i j:I):source5 ℓ H W r B i j=matter W B i*met ℓ H W r i j:=by
  unfold source5;rw [normF]
  cases i with
  | inl i=>cases j <;>simp [magnetic,inv,met,matter,Fintype.sum_sum_type] <;>ring
  | inr i=>cases j with
    | inl j=>simp [magnetic,inv,met,matter,Fintype.sum_sum_type]
    | inr j=>fin_cases i <;>fin_cases j <;>norm_num [magnetic,inv,met,matter,Fintype.sum_sum_type,Fin.sum_univ_two] <;> ring_nf <;> by_cases w:W=0 <;> simp [w] <;> field_simp [w] <;>ring
#print axioms ricci_product
#print axioms sourced
end AdS5CFT4.Gauge.MagneticBTZ

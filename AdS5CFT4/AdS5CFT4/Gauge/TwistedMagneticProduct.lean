import AdS5CFT4.Gauge.TwistedMagneticHyperbolic
/-! Actual 5d product metric, inverse, connection and Ricci contractions.
The external AdS3 EF patch has r>0 (H=0 is the BPS vacuum); the H²
coordinate patch has y>0 and __distinct__ radius square W. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic
open Matrix Real
open AdS5CFT4.Gauge.MagneticBTZ (g gi dx C ric inv_actual ricci3)
open scoped BigOperators
abbrev J:=Fin 3
abbrev I:=J⊕P
def met (l H W r y:ℝ):I→I→ℝ
  | .inl i,.inl j=>g l H r i j | .inr i,.inr j=>hg W y i j | _,_=>0
def inv (l H W r y:ℝ):I→I→ℝ
  | .inl i,.inl j=>gi l H r i j | .inr i,.inr j=>hi W y i j | _,_=>0
def pdir (i:I)(F:ℝ→ℝ→ℝ)(r y:ℝ):ℝ:=match i with
  | .inl k=>dx k (fun t=>F t y) r
  | .inr k=>dy k (F r) y
def extC (A:J→J→J→ℝ)(B:P→P→P→ℝ):I→I→I→ℝ
  | .inl i,.inl j,.inl k=>A i j k | .inr i,.inr j,.inr k=>B i j k | _,_,_=>0
def extR (A:J→J→ℝ)(B:P→P→ℝ):I→I→ℝ
  | .inl i,.inl j=>A i j | .inr i,.inr j=>B i j | _,_=>0
def conn (l H W r y:ℝ)(k i j:I):ℝ:=∑q:I,inv l H W r y k q/2*
    (pdir i (fun s t=>met l H W s t q j) r y+
     pdir j (fun s t=>met l H W s t q i) r y-
     pdir q (fun s t=>met l H W s t i j) r y)
def Ric (l H W r y:ℝ)(i j:I):ℝ:=∑k:I,
   (pdir k (fun s t=>conn l H W s t k i j) r y-
    pdir j (fun s t=>conn l H W s t k i k) r y+
    ∑q:I,(conn l H W r y k k q*conn l H W r y q i j-
           conn l H W r y k j q*conn l H W r y q k i))
private theorem dc (i:J)(c r:ℝ):dx i (fun _=>c) r=0:=by simp [dx]
private theorem hc (i:P)(c y:ℝ):dy i (fun _=>c) y=0:=by simp [dy]

theorem product_inverse {l W r y:ℝ}(hl:0<l)(hw:0<W)(hr:0<r)(hy:0<y)(H:ℝ)(i j:I):
    ∑k:I,inv l H W r y i k*met l H W r y k j=if i=j then 1 else 0:=by
  rcases i with i|i <;>rcases j with j|j
  · simpa [inv,met,Fintype.sum_sum_type] using inv_actual hl hr H i j
  · simp [inv,met,Fintype.sum_sum_type]
  · simp [inv,met,Fintype.sum_sum_type]
  · simpa [inv,met,Fintype.sum_sum_type] using inverse_hyperbolic hw hy i j

theorem actual_product_connection (l H W r y:ℝ)(k i j:I):
    conn l H W r y k i j=extC (C l H r) (hC W y) k i j:=by
  rcases k with k|k <;>rcases i with i|i <;>rcases j with j|j <;>
    simp [conn,extC,inv,met,pdir,dc,hc,Fintype.sum_sum_type,C,hC]

theorem actual_product_ricci (l H W r y:ℝ)(i j:I):
    Ric l H W r y i j=extR (ric l H r) (hRic W y) i j:=by
  unfold Ric;simp_rw [actual_product_connection]
  rcases i with i|i <;>rcases j with j|j <;>
    simp [extC,extR,pdir,dc,hc,Fintype.sum_sum_type,ric,hRic]

def factorRic (l W:ℝ)(i:I):ℝ:=match i with
  | .inl _=> -2/l^2 | .inr _=> -1/W
theorem actual_ricci {l W r y:ℝ}(hl:0<l)(hw:0<W)(hr:0<r)(hy:0<y)(H:ℝ)(i j:I):
    Ric l H W r y i j=factorRic l W i*met l H W r y i j:=by
  rw [actual_product_ricci]
  rcases i with i|i <;>rcases j with j|j <;>
    simp [extR,met,factorRic,ricci3 hl hr,actual_curvature hw hy]

#print axioms product_inverse
#print axioms actual_product_connection
#print axioms actual_product_ricci
#print axioms actual_ricci
end AdS5CFT4.Gauge.TwistedMagnetic

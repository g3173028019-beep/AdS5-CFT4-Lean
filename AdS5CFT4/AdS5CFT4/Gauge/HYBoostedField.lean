import AdS5CFT4.Gauge.HYEinsteinJet
/-! # Actual two-plane Hessian of the boosted velocity coefficient field
The second-order field is obtained from normalized u_v, b^{-4},
the true convective acceleration, and the shear projector. It is not
defined by inserting the desired Ricci source into an array.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
def vel (z:ℝ) (k l i:Nat) (s t:ℝ):=M z k i*s+M z l i*t
def vnorm (z:ℝ) (k l:Nat) (s t:ℝ):=sum5 (fun i=>(vel z k l i s t)^2)
def bquad (z:ℝ) (k l:Nat) (s t:ℝ):=MM z k k*s^2+(MM z k l+MM z l k)*s*t+MM z l l*t^2
def accel (z:ℝ) (k l i:Nat) (s t:ℝ):=MM z k i*s+MM z l i*t
def projected (z:ℝ) (k l i:Nat) (s t:ℝ):=sum5 (fun j=>vel z k l j s t*S z j i)
def field2 (b:Base) (z:ℝ) (i j k l:Nat) (s t:ℝ):ℝ:=
  if (i=0 ∧ j=0) then b.R^2*(vnorm z k l s t-2*bquad z k l s t)
  else if (min i j=0 ∧ max i j=1) then vnorm z k l s t/2
  else if (min i j=0 ∧ 2 ≤ max i j) then b.r*accel z k l (max i j) s t-b.r^2*b.F*projected z k l (max i j) s t
  else if (2 ≤ i ∧ 2 ≤ j) then b.R^2*vel z k l i s t*vel z k l j s t else 0
private theorem mm_sym (z:ℝ) (k l:Fin 5):MM z k l=MM z l k:=by
  fin_cases k <;>fin_cases l <;>norm_num [MM,M,sum5] <;>ring
theorem field_coeff (b:Base) (z s t:ℝ) (i j k l:Fin 5) (K:2 ≤ k.val) (L:2 ≤ l.val):
    field2 b z i j k l s t = dg b z k i j 2*s+dg b z l i j 2*t+
      ddg b z k k i j 2*s^2/2+ddg b z k l i j 2*s*t+ddg b z l l i j 2*t^2/2:=by
  have k0:k.val≠0:=by omega
  have k1:k.val≠1:=by omega
  have l0:l.val≠0:=by omega
  have l1:l.val≠1:=by omega
  have gd (x:Nat) (x0:x≠0) (x1:x≠1):dg b z x i j 2=
      (if min i.val j.val=0 ∧ 2 ≤ max i.val j.val then b.r*MM z x (max i.val j.val)-b.r^2*b.F*MS z x (max i.val j.val) else 0):=by
    rw [dg,if_neg x1,if_neg x0];rfl
  have dd (x y:Nat) (x0:x≠0) (x1:x≠1) (y0:y≠0) (y1:y≠1):ddg b z x y i j 2=
      (if i.val=0 ∧ j.val=0 then b.R^2*(2*MMt z x y-4*MM z x y)
       else if min i.val j.val=0 ∧ max i.val j.val=1 then MMt z x y
       else if 2 ≤ i.val ∧ 2 ≤ j.val then b.R^2*(M z x i*M z y j+M z y i*M z x j) else 0):=by
    rw [ddg,if_neg (not_or.mpr ⟨x0,y0⟩),if_neg (fun h=>x1 h.1),if_neg x1,if_neg y1];rfl
  rw [gd _ k0 k1,gd _ l0 l1,dd _ _ k0 k1 k0 k1,dd _ _ k0 k1 l0 l1,dd _ _ l0 l1 l0 l1]
  unfold field2 vnorm bquad accel projected vel
  have h:=mm_sym z k l
  rw [←h]
  unfold MMt MS sum5
  split_ifs <;>first | omega | ring
private theorem mixed_poly (a b c d e:ℝ):
    deriv (fun s:ℝ=>deriv (fun t:ℝ=>a*s+b*t+c*s^2/2+d*s*t+e*t^2/2) 0) 0=d:=by
  have d1 (s:ℝ):HasDerivAt (fun t:ℝ=>a*s+b*t+c*s^2/2+d*s*t+e*t^2/2) (b+d*s) 0:=by
    have t:=hasDerivAt_id (0:ℝ);have t2:=hasDerivAt_pow 2 (0:ℝ)
    apply (((((hasDerivAt_const (0:ℝ) (a*s)).add (t.const_mul b)).add_const (c*s^2/2)).add (t.const_mul (d*s))).add ((t2.const_mul e).div_const 2)).congr_deriv
    norm_num <;>ring
  have e1:(fun s:ℝ=>deriv (fun t:ℝ=>a*s+b*t+c*s^2/2+d*s*t+e*t^2/2) 0)=(fun s=>b+d*s):=funext fun s=>(d1 s).deriv
  rw [e1];simpa only [id_eq,mul_one] using (((hasDerivAt_id (0:ℝ)).const_mul d).const_add b).deriv
theorem original_spatial_hessian (b:Base) (z:ℝ) (i j k l:Fin 5) (K:2 ≤ k.val) (L:2 ≤ l.val):
    deriv (fun s:ℝ=>deriv (fun t:ℝ=>field2 b z i j k l s t) 0) 0 = ddg b z k l i j 2:=by
  simp_rw [field_coeff b z _ _ i j k l K L]
  exact mixed_poly _ _ _ _ _
#print axioms original_spatial_hessian
end AdS5CFT4.Gauge.FluidGravity.EJ


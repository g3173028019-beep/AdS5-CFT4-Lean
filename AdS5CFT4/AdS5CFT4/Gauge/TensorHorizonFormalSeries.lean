import AdS5CFT4.Gauge.TensorHorizonContinuation
/-! Compatible all-order formal Frobenius series, not merely
unrelated finite jets. The exact residual row depends only on
Taylor data up to the next coefficient. Successive corrections
preserve previously fixed coefficients, so the resulting formal
power series solves the original complete polynomial differential
equation. Analytic convergence of this formal series remains a
separate local question. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex PowerSeries
open scoped PowerSeries
theorem shifted_deriv_congr {j d m:ℕ} (p:d≤j) {Y Z:ℂ⟦X⟧}
    (H:∀r≤m,coeff r Y=coeff r Z):
    coeff m (X^j*(derivative^[d]) Y)=coeff m (X^j*(derivative^[d]) Z):=by
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  by_cases e:j≤m
  · rw [if_pos e,if_pos e,coeff_iterate_derivative,coeff_iterate_derivative,H (m-j+d) (by omega)]
  · rw [if_neg e,if_neg e]
theorem lower_coeff_congr {m:ℕ} {Y Z:ℂ⟦X⟧} (H:∀r≤m,coeff r Y=coeff r Z) (q κ:ℂ):
    coeff m (lowerOp q κ Y)=coeff m (lowerOp q κ Z):=by
  have A (j:ℕ) (p:2≤j):coeff m (X^j*derivative (derivative Y))=coeff m (X^j*derivative (derivative Z)):=shifted_deriv_congr p H
  have B (j:ℕ) (p:1≤j):coeff m (X^j*derivative Y)=coeff m (X^j*derivative Z):=shifted_deriv_congr p H
  have B1:coeff m (X*derivative Y)=coeff m (X*derivative Z):=by simpa only [pow_one] using B 1 (by norm_num)
  have C:coeff m (X*Y)=coeff m (X*Z):=by
    simpa only [pow_one,Function.iterate_zero,id_eq] using shifted_deriv_congr (d:=0) (j:=1) (by norm_num) H
  unfold lowerOp lowP lowQ seriesR
  simp only [add_mul,sub_mul,mul_assoc,map_add,map_sub,coeff_C_mul]
  rw [A 2 (by norm_num),A 3 (by norm_num),A 4 (by norm_num),A 5 (by norm_num),
    B1,B 2 (by norm_num),B 3 (by norm_num),B 4 (by norm_num),H m le_rfl,C]
theorem residual_coeff_congr {m:ℕ} {Y Z:ℂ⟦X⟧} (H:∀r≤m+1,coeff r Y=coeff r Z) (q κ:ℂ):
    coeff m (residual q κ Y)=coeff m (residual q κ Z):=by
  rw [residual_coeff,residual_coeff,H (m+1) le_rfl,
    lower_coeff_congr (fun r hr=>H r (hr.trans (Nat.le_succ m))) q κ]
def towerJet (n:ℕ) (κ:ℂ) (a:Fin n→ℂ) (an:ℂ):ℕ→ℂ⟦X⟧
  | 0=>jet n a+monomial n an
  | d+1=>let Y:=towerJet n κ a an d
    Y+monomial (n+d+1) (-coeff (n+d) (residual (horizonQ n) κ Y)/indicial (horizonQ n) (n+d))
theorem tower_same (n:ℕ) (κ:ℂ) (a:Fin n→ℂ) (an:ℂ) {d r:ℕ} (h:r≤n+d):
    coeff r (towerJet n κ a an (d+1))=coeff r (towerJet n κ a an d):=by
  rw [towerJet,map_add,coeff_monomial,if_neg (show r≠n+d+1 by omega),add_zero]
theorem tower_stable (n:ℕ) (κ:ℂ) (a:Fin n→ℂ) (an:ℂ) {r d t:ℕ} (h:r≤n+d):
    coeff r (towerJet n κ a an (d+t))=coeff r (towerJet n κ a an d):=by
  induction t with
  | zero=>simp
  | succ t ih =>
    exact (tower_same n κ a an (d:=d+t) (r:=r) (by omega)).trans ih
theorem tower_good {n:ℕ} (hn:0<n) (κ:ℂ) (a:Fin n→ℂ) (an:ℂ)
    (H:∀i:Fin n,coeff i (residual (horizonQ n) κ (jet n a))=0) (d:ℕ):
    ∀r<n+d,coeff r (residual (horizonQ n) κ (towerJet n κ a an d))=0:=by
  induction d with
  | zero =>
    intro r hr
    have p:r<n:=by simpa using hr
    rw [towerJet,residual_add,map_add]
    have E:=H ⟨r,p⟩
    have F:=nth_coefficient_free hn κ an (⟨r,p⟩:Fin n)
    change coeff r (residual (horizonQ n) κ (jet n a))=0 at E
    change coeff r (residual (horizonQ n) κ (monomial n an))=0 at F
    rw [E,F,add_zero]
  | succ d ih =>
    intro r hr
    have p:r≤n+d:=by omega
    have nz:indicial (horizonQ n) (n+d)≠0:=by
      intro e;have j: n+d+1=n:=(indicial_matsubara n (n+d)).mp e;omega
    rw [towerJet,residual_add,map_add,new_coefficient_response p]
    by_cases e:r=n+d
    · subst r;rw [if_pos rfl];field_simp [nz] <;>ring
    · rw [if_neg e,add_zero];exact ih r (lt_of_le_of_ne p e)
def formalTower (n:ℕ) (κ:ℂ) (a:Fin n→ℂ) (an:ℂ):ℂ⟦X⟧:=
  PowerSeries.mk (fun r=>coeff r (towerJet n κ a an r))
theorem formal_tower_coeff (n:ℕ) (κ:ℂ) (a:Fin n→ℂ) (an:ℂ) {r d:ℕ} (p:r≤d):
    coeff r (formalTower n κ a an)=coeff r (towerJet n κ a an d):=by
  unfold formalTower;rw [coeff_mk]
  have H:=tower_stable n κ a an (d:=r) (r:=r) (t:=d-r) (by omega)
  rw [show r+(d-r)=d by omega] at H;exact H.symm
theorem formal_tower_original {n:ℕ} (hn:0<n) (κ:ℂ) (a:Fin n→ℂ) (an:ℂ)
    (H:∀i:Fin n,coeff i (residual (horizonQ n) κ (jet n a))=0):
    residual (horizonQ n) κ (formalTower n κ a an)=0:=by
  ext m
  have E:∀r≤m+1,coeff r (formalTower n κ a an)=coeff r (towerJet n κ a an (m+1)):=
    fun r hr=>formal_tower_coeff n κ a an hr
  rw [residual_coeff_congr E,map_zero]
  exact tower_good hn κ a an H (m+1) m (by omega)
theorem formal_tower_initial {n:ℕ} (κ:ℂ) (a:Fin n→ℂ) (an:ℂ):
    (∀i:Fin n,coeff i (formalTower n κ a an)=a i) ∧ coeff n (formalTower n κ a an)=an:=by
  constructor
  · intro i
    unfold formalTower;rw [coeff_mk]
    have H:=tower_stable n κ a an (d:=0) (r:=i.val) (t:=i.val) (by have z:=i.isLt;omega)
    rw [zero_add] at H
    rw [H,towerJet,map_add,coeff_monomial,if_neg i.isLt.ne,add_zero,jet_coeff]
  · unfold formalTower;rw [coeff_mk]
    have H:=tower_stable n κ a an (d:=0) (r:=n) (t:=n) (by omega)
    rw [zero_add] at H
    rw [H,towerJet, map_add,coeff_monomial_same]
    unfold jet;rw [map_sum]
    have z:(∑j:Fin n,coeff n (C (a j)*monomial j 1))=0:=Finset.sum_eq_zero (fun j _=>by
      rw [coeff_C_mul,coeff_monomial,if_neg j.isLt.ne.symm,mul_zero])
    rw [z,zero_add]
#print axioms formal_tower_original
#print axioms formal_tower_initial
end AdS5CFT4.Gauge.TensorMomentum.Frobenius


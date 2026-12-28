import AdS5CFT4.Gauge.RP5KKEnergySum
/-! Complete unprojected S5 KK simultaneous total-energy cutoff.
Closes the previously explicitly pending common 10d regulator
of the independently checked Moduli.KKWeylPrimaryChar; not a
reproof of the levelwise anomaly or sharp P prescription.
Reuse RP5KK moment and absolutely-summable product tools. -/
noncomputable section
namespace AdS5CFT4.Gauge.S5KKCommon
open Real AdS5CFT4.Moduli.KKWeyl
open AdS5CFT4.Gauge.RP5KK (mom mom_hasSum desc desc_hasSum desc_first_hasSum real_pair_hasSum)
def pBody(y:ℝ)(n:ℕ):ℝ:=y^(2*(n+2))*primaryChar (n+2) y
def pEnergy(y:ℝ)(n:ℕ):ℝ:=y^(2*(n+2))*primaryEnergy (n+2) y
def sumA(y:ℝ):ℝ:=A0 y*mom 0 (y^2)+A1 y*mom 1 (y^2)+A2 y*mom 2 (y^2)+
    A3 y*mom 3 (y^2)+A4 y*mom 4 (y^2)
def sumB(y:ℝ):ℝ:=B0 y*mom 0 (y^2)+B1 y*mom 1 (y^2)+B2 y*mom 2 (y^2)+
    B3 y*mom 3 (y^2)+B4 y*mom 4 (y^2)+B5 y*mom 5 (y^2)
def bodySum(y:ℝ):ℝ:=pBody y 0+pBody y 1+y^8*sumA y
def energySum(y:ℝ):ℝ:=pEnergy y 0+pEnergy y 1+y^8*sumB y
theorem y2norm {y:ℝ}(hy:0<y)(hy1:y<1):‖y^2‖<1:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_lt_one₀ hy.le hy1 (by norm_num)
theorem body_hasSum {y:ℝ}(hy:0<y)(hy1:y<1):
    HasSum (pBody y) (bodySum y):=by
  have T:=y2norm hy hy1
  have f0:=mom_hasSum T 0
  have f1:=mom_hasSum T 1
  have f2:=mom_hasSum T 2
  have f3:=mom_hasSum T 3
  have f4:=mom_hasSum T 4
  have H:=((((f0.mul_left (A0 y)).add (f1.mul_left (A1 y))).add (f2.mul_left (A2 y))).add
    (f3.mul_left (A3 y))).add (f4.mul_left (A4 y)) |>.mul_left (y^8)
  rw [←hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,bodySum]
  convert H using 1
  · funext n
    unfold pBody
    rw [show n+2+2=n+4 by omega,primary_massive n]
    rw [show 2*(n+4)=8+2*n by omega,pow_add,pow_mul]
    ring
  · unfold sumA;ring
theorem energy_hasSum {y:ℝ}(hy:0<y)(hy1:y<1):
    HasSum (pEnergy y) (energySum y):=by
  have T:=y2norm hy hy1
  have f0:=mom_hasSum T 0
  have f1:=mom_hasSum T 1
  have f2:=mom_hasSum T 2
  have f3:=mom_hasSum T 3
  have f4:=mom_hasSum T 4
  have f5:=mom_hasSum T 5
  have H:=(((((f0.mul_left (B0 y)).add (f1.mul_left (B1 y))).add (f2.mul_left (B2 y))).add
    (f3.mul_left (B3 y))).add (f4.mul_left (B4 y))).add (f5.mul_left (B5 y)) |>.mul_left (y^8)
  rw [←hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,energySum]
  convert H using 1
  · funext n
    unfold pEnergy
    rw [show n+2+2=n+4 by omega,primary_energy_massive n]
    rw [show 2*(n+4)=8+2*n by omega,pow_add,pow_mul]
    ring
  · unfold sumB;ring
def rawPair(y:ℝ)(q:ℕ×ℕ):ℝ:=
    y^(2*(q.1+2)+2*q.2)*desc q.2*
      (primaryEnergy (q.1+2) y+2*q.2*primaryChar (q.1+2) y)/4
def totalEnergy(y:ℝ):ℝ:=∑'q:ℕ×ℕ,rawPair y q
theorem true_total_hasSum {y:ℝ}(hy:0<y)(hy1:y<1):
    HasSum (rawPair y) ((energySum y/(1-y^2)^4+
      8*bodySum y*y^2/(1-y^2)^5)/4):=by
  have T:=y2norm hy hy1
  have A:=real_pair_hasSum (energy_hasSum hy hy1) (desc_hasSum T)
  have B:=real_pair_hasSum (body_hasSum hy hy1) (desc_first_hasSum T)
  have E:=(A.add (B.mul_left (2:ℝ))).mul_left (1/4:ℝ)
  convert E using 1
  · funext q
    unfold rawPair pBody pEnergy
    rw [pow_add,pow_mul]
    ring
  · ring
theorem actual_total_sum {y:ℝ}(hy:0<y)(hy1:y<1):
    totalEnergy y=(energySum y/(1-y^2)^4+8*bodySum y*y^2/(1-y^2)^5)/4:=
  (true_total_hasSum hy hy1).tsum_eq
theorem actual_absolute_pairs {y:ℝ}(hy:0<y)(hy1:y<1):Summable (fun q:ℕ×ℕ=>|rawPair y q|):=by
  simpa [Real.norm_eq_abs] using (true_total_hasSum hy hy1).summable.norm
#print axioms body_hasSum
#print axioms energy_hasSum
#print axioms true_total_hasSum
#print axioms actual_absolute_pairs
end AdS5CFT4.Gauge.S5KKCommon

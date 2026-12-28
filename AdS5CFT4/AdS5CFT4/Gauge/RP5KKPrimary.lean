import AdS5CFT4.Gauge.RP5KKMoments
import AdS5CFT4.Moduli.KKWeylPrimaryChar
/-! Original fieldwise signed half-BPS KK primary characters.
The physical O3 projection preserves sixteen supercharges: the
bottom [0,p,0] scalar has parity (−1)^p, hence complete even-p
multiplets survive (including the two-form/fermion worldsheet
projection, not a naive scalar parity applied to every field).
Free antipodal action has no fixed-sector local supergravity
tower. Source hep-th/0006140v2 §3.1 Table4 and full IIB spectrum
of 1410.3273 Table6, as used in the existing checked primary
character. No p=1 doubleton is added. -/
noncomputable section
namespace AdS5CFT4.Gauge.RP5KK
open Real AdS5CFT4.Moduli.KKWeyl
def level(n:ℕ):ℕ:=2*n+2
theorem actual_even_levels(p:ℕ):
    (2≤p ∧ p%2=0) ↔ ∃!n,level n=p:=by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨p/2-1,?_,?_⟩
    · unfold level;omega
    · intro n hn
      unfold level at hn
      omega
  · rintro ⟨n,hn,_⟩
    unfold level at hn
    omega
def prim(y:ℝ)(n:ℕ):ℝ:=y^(2*level n)*primaryChar (level n) y
def primE(y:ℝ)(n:ℕ):ℝ:=y^(2*level n)*primaryEnergy (level n) y
def sumA(y:ℝ):ℝ:=A0 y*mom 0 (y^4)+2*A1 y*mom 1 (y^4)+4*A2 y*mom 2 (y^4)+
    8*A3 y*mom 3 (y^4)+16*A4 y*mom 4 (y^4)
def sumB(y:ℝ):ℝ:=B0 y*mom 0 (y^4)+2*B1 y*mom 1 (y^4)+4*B2 y*mom 2 (y^4)+
    8*B3 y*mom 3 (y^4)+16*B4 y*mom 4 (y^4)+32*B5 y*mom 5 (y^4)
def primarySum(y:ℝ):ℝ:=prim y 0+y^8*sumA y
def primaryESum(y:ℝ):ℝ:=primE y 0+y^8*sumB y
theorem y4norm {y:ℝ}(hy:0<y)(hy1:y<1):‖y^4‖<1:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_lt_one₀ hy.le hy1 (by norm_num)
theorem primary_hasSum {y:ℝ}(hy:0<y)(hy1:y<1):
    HasSum (prim y) (primarySum y):=by
  have T:=y4norm hy hy1
  have f0:HasSum (fun k:ℕ=>(k:ℝ)^0*(y^4)^k) (mom 0 (y^4)):=mom_hasSum T 0
  have f1:=mom_hasSum T 1
  have f2:=mom_hasSum T 2
  have f3:=mom_hasSum T 3
  have f4:=mom_hasSum T 4
  have H:=((((f0.mul_left (A0 y)).add (f1.mul_left (2*A1 y))).add (f2.mul_left (4*A2 y))).add
    (f3.mul_left (8*A3 y))).add (f4.mul_left (16*A4 y)) |>.mul_left (y^8)
  rw [←hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,primarySum]
  convert H using 1
  · funext n
    have E:level (n+1)=2*n+4:=by unfold level;omega
    unfold prim
    rw [E,primary_massive (2*n)]
    rw [show 2*(2*n+4)=8+4*n by omega,pow_add,pow_mul]
    push_cast
    ring
  · unfold sumA
    ring
theorem primary_energy_hasSum {y:ℝ}(hy:0<y)(hy1:y<1):
    HasSum (primE y) (primaryESum y):=by
  have T:=y4norm hy hy1
  have f0:=mom_hasSum T 0
  have f1:=mom_hasSum T 1
  have f2:=mom_hasSum T 2
  have f3:=mom_hasSum T 3
  have f4:=mom_hasSum T 4
  have f5:=mom_hasSum T 5
  have H:=(((((f0.mul_left (B0 y)).add (f1.mul_left (2*B1 y))).add (f2.mul_left (4*B2 y))).add
    (f3.mul_left (8*B3 y))).add (f4.mul_left (16*B4 y))).add (f5.mul_left (32*B5 y)) |>.mul_left (y^8)
  rw [←hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,primaryESum]
  convert H using 1
  · funext n
    have E:level (n+1)=2*n+4:=by unfold level;omega
    unfold primE
    rw [E,primary_energy_massive (2*n)]
    rw [show 2*(2*n+4)=8+4*n by omega,pow_add,pow_mul]
    push_cast
    ring
  · unfold sumB
    ring
#print axioms actual_even_levels
#print axioms primary_hasSum
#print axioms primary_energy_hasSum
end AdS5CFT4.Gauge.RP5KK

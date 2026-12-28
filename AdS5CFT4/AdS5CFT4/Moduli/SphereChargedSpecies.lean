import AdS5CFT4.Moduli.SphereChargedTrace
/-! Ordinary thermal species of the actual charged singleton.
Use b=β/(2L)>0 and χ=μ_R L. The two scalar charges are ±2
in twice-charge units, four neutral; the Weyl states carry
±1; vector helicities are neutral. With |χ|<1 each oscillator
has a strictly positive grand-energy gap. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Filter Set Finset
open scoped Topology

def seedE2(i:Fin 6):ℝ:=![2,2,2,4,3,3] i
def r2(i:Fin 6):ℝ:=![-2,0,2,0,-1,1] i
def deg(j:ℕ)(i:Fin 6):ℝ:=
  ![(j+1:ℝ)^2,4*(j+1)^2,(j+1)^2,2*(j+1)*(j+3),4*(j+1)*(j+2),4*(j+1)*(j+2)] i
def gap(χ:ℝ)(j:ℕ)(i:Fin 6):ℝ:=seedE2 i+2*j-χ*r2 i
def fug(b χ:ℝ)(j:ℕ)(i:Fin 6):ℝ:=exp (-b*gap χ j i)
def boseSpecies:Finset (Fin 6):={0,1,2,3}
def fermiSpecies:Finset (Fin 6):={4,5}
def speciesTrace(b χ:ℝ)(j:ℕ):ℝ:=∑i:Fin 6,deg j i*fug b χ j i
def total(b χ:ℝ):ℝ:=ZB (exp (-b)) (b*χ)+ZF (exp (-b)) (b*χ)

theorem deg_pos(j:ℕ)(i:Fin 6):0<deg j i:=by fin_cases i <;>simp [deg] <;>positivity
theorem gap_lower{χ:ℝ}(H:|χ|<1)(j:ℕ)(i:Fin 6):
    2*(1-|χ|)+2*j≤gap χ j i:=by
  have x1:χ≤|χ|:=le_abs_self _
  have x2:-χ≤|χ|:=neg_le_abs _
  fin_cases i <;>simp [gap,seedE2,r2] <;>linarith [abs_nonneg χ]
theorem gap_pos{χ:ℝ}(H:|χ|<1)(j:ℕ)(i:Fin 6):0<gap χ j i:=by
  have A:=gap_lower H j i
  linarith [show 0≤(j:ℝ) by positivity]
theorem fug_range{b χ:ℝ}(bp:0<b)(H:|χ|<1)(j:ℕ)(i:Fin 6):0<fug b χ j i ∧ fug b χ j i<1:=by
  unfold fug
  exact ⟨exp_pos _,exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr bp) (gap_pos H j i))⟩
theorem fug_uniform{b χ:ℝ}(bp:0<b)(H:|χ|<1)(j:ℕ)(i:Fin 6):
    fug b χ j i≤exp (-b*(2*(1-|χ|))):=by
  unfold fug
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (by linarith [gap_lower H j i,show 0≤(j:ℝ) by positivity]) (neg_nonpos.mpr bp.le)
theorem fug_winding(b χ:ℝ)(j n:ℕ)(i:Fin 6):
    fug b χ j i^n=fug ((n:ℝ)*b) χ j i:=by
  unfold fug
  rw [←exp_nat_mul]
  congr 1
  ring

theorem fug_expanded(b χ:ℝ)(j:ℕ)(i:Fin 6):
    fug b χ j i=exp (-b*seedE2 i)*((exp (-b))^2)^j*exp (b*χ*r2 i):=by
  unfold fug gap
  have E:-b*(seedE2 i+2*j-χ*r2 i)=-b*seedE2 i+(2*j:ℝ)*(-b)+b*χ*r2 i:=by ring
  rw [E,exp_add,exp_add]
  have Q:exp ((2*j:ℝ)*(-b))=((exp (-b))^2)^j:=by
    rw [←exp_nat_mul,←exp_nat_mul]
    congr 1;ring
  rw [Q]

theorem species_bose_trace(b χ:ℝ)(j:ℕ):
    (∑i∈boseSpecies,deg j i*fug b χ j i)=bosonShell (exp (-b)) (b*χ) j:=by
  rw [(literal_charged_shells (exp (-b)) (b*χ) j).1]
  unfold boseSpecies
  simp [fug_expanded,deg,seedE2,r2,weight2]
  rw [show exp (-(b*2))=(exp (-b))^2 by rw [←exp_nat_mul];congr 1;ring,
    show exp (-(b*4))=(exp (-b))^4 by rw [←exp_nat_mul];congr 1;ring]
  rw [show b*χ*2=2*(b*χ) by ring]
  ring
theorem species_fermi_trace(b χ:ℝ)(j:ℕ):
    (∑i∈fermiSpecies,deg j i*fug b χ j i)=fermionShell (exp (-b)) (b*χ) j:=by
  rw [(literal_charged_shells (exp (-b)) (b*χ) j).2]
  unfold fermiSpecies
  simp [fug_expanded,deg,seedE2,r2,weight1]
  rw [show exp (-(b*3))=(exp (-b))^3 by rw [←exp_nat_mul];congr 1;ring]
  ring
theorem actual_species_sum{b χ:ℝ}(bp:0<b):HasSum (speciesTrace b χ) (total b χ):=by
  have y0:0≤exp (-b):=(exp_pos _).le
  have y1:exp (-b)<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr bp)
  obtain ⟨B,F⟩:=actual_charged_trace y0 y1 (b*χ)
  have E:speciesTrace b χ=(fun j=>bosonShell (exp (-b)) (b*χ) j+fermionShell (exp (-b)) (b*χ) j):=by
    funext j
    rw [←species_bose_trace,←species_fermi_trace]
    unfold speciesTrace
    rw [←Finset.sum_union (show Disjoint boseSpecies fermiSpecies by decide),show boseSpecies∪fermiSpecies=Finset.univ by decide]
  rw [E,total,ZB,ZF,B.tsum_eq,F.tsum_eq]
  exact B.add F

#print axioms gap_pos
#print axioms actual_species_sum
end AdS5CFT4.Moduli.ChargedLetters

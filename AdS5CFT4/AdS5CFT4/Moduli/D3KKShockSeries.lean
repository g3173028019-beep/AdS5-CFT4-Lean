import AdS5CFT4.Moduli.D3KKShockScreen
import Mathlib.Analysis.SpecificLimits.Normed
/-! Exact coincident angular degeneracy series. The physical scalar
zonal projector supplies d_l/π³, with d_l as below, independently
of the measured shifted masses of the shock. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKShock
open Filter Real Set
open scoped Topology

-- Kept separate from the heavy zonal cache closure.
def multiplicity(l:ℕ):ℝ:=((l:ℝ)+1)*((l:ℝ)+2)^2*((l:ℝ)+3)/12
theorem mult_nonneg(l:ℕ):0≤multiplicity l:=by unfold multiplicity;positivity
@[simp] theorem mult_zero:multiplicity 0=1:=by norm_num [multiplicity]

theorem choose_three(l:ℕ):6*((l+3).choose 3:ℝ)=((l:ℝ)+1)*((l:ℝ)+2)*((l:ℝ)+3):=by
  have H:=Nat.ascFactorial_eq_factorial_mul_choose l 3
  norm_num [Nat.ascFactorial_succ,Nat.factorial] at H
  have C:=congrArg (fun x:ℕ=>(x:ℝ)) H.symm
  push_cast at C
  linear_combination C

theorem choose_four(l:ℕ):24*((l+4).choose 4:ℝ)=((l:ℝ)+1)*((l:ℝ)+2)*((l:ℝ)+3)*((l:ℝ)+4):=by
  have H:=Nat.ascFactorial_eq_factorial_mul_choose l 4
  norm_num [Nat.ascFactorial_succ,Nat.factorial] at H
  have C:=congrArg (fun x:ℕ=>(x:ℝ)) H.symm
  push_cast at C
  linear_combination C

theorem mult_choose(l:ℕ):multiplicity l=2*((l+4).choose 4:ℝ)-((l+3).choose 3:ℝ):=by
  unfold multiplicity
  linear_combination -choose_four l / 12+choose_three l / 6

theorem generating {z:ℝ}(hz:|z|<1):
    HasSum (fun l:ℕ=>multiplicity l*z^l) ((1+z)/(1-z)^5):=by
  have h:‖z‖<1:=by simpa using hz
  have nz:1-z≠0:=by
    intro E
    have Q:z=1:=by linarith
    rw [Q] at hz
    norm_num at hz
  have H:=(hasSum_choose_mul_geometric_of_norm_lt_one 4 h).mul_left 2
  have J:=hasSum_choose_mul_geometric_of_norm_lt_one 3 h
  convert H.sub J using 1
  · funext l;rw [mult_choose];ring
  · field_simp [nz] <;> ring

theorem mass_bounds(l:ℕ):(l:ℝ)+2≤massHat l ∧ massHat l≤(l:ℝ)+3:=by
  have p:0<massHat l:=massHat_pos l
  have S:massHat l^2=((l:ℝ)+2)^2+2:=by rw [massHat_sq];unfold modeSq;ring
  have lp:0≤(l:ℝ):=by positivity
  constructor <;> nlinarith

def term(l:ℕ)(r:ℝ):ℝ:=multiplicity l*exp (-massHat l*r)
def total(r:ℝ):ℝ:=∑'l:ℕ,term l r
def geo(z:ℝ):ℝ:=(1+z)/(1-z)^5

theorem weighted_exp {r:ℝ}(hr:0<r)(a:ℝ):
    HasSum (fun l:ℕ=>multiplicity l*exp (-((l:ℝ)+a)*r))
      (exp (-a*r)*geo (exp (-r))):=by
  have hz:|exp (-r)|<1:=by rw [abs_of_pos (exp_pos _)];exact exp_lt_one_iff.mpr (by linarith)
  have S:=(generating hz).mul_left (exp (-a*r))
  convert S using 1
  · funext l
    rw [←Real.exp_natCast_mul,←mul_assoc, mul_comm (exp (-a*r)) (multiplicity l),mul_assoc,←Real.exp_add]
    congr 1
    ring
  · rfl

theorem term_sandwich {r:ℝ}(hr:0<r)(l:ℕ):
    multiplicity l*exp (-((l:ℝ)+3)*r)≤term l r ∧
      term l r≤multiplicity l*exp (-((l:ℝ)+2)*r):=by
  have B:=mass_bounds l
  unfold term
  constructor <;> apply mul_le_mul_of_nonneg_left _ (mult_nonneg l) <;>
    apply exp_le_exp.mpr <;> nlinarith

theorem sum_exists {r:ℝ}(hr:0<r):Summable fun l=>term l r:=by
  apply Summable.of_nonneg_of_le (fun l=>mul_nonneg (mult_nonneg l) (exp_pos _).le)
    (fun l=>(term_sandwich hr l).2) (weighted_exp hr 2).summable

theorem total_sandwich {r:ℝ}(hr:0<r):
    exp (-3*r)*geo (exp (-r))≤total r ∧ total r≤exp (-2*r)*geo (exp (-r)):=by
  have H:=sum_exists hr
  have A:=weighted_exp hr 3
  have B:=weighted_exp hr 2
  unfold total
  constructor
  · rw [←A.tsum_eq]
    exact A.summable.tsum_le_tsum (fun l=>(term_sandwich hr l).1) H
  · rw [←B.tsum_eq]
    exact H.tsum_le_tsum (fun l=>(term_sandwich hr l).2) B.summable

#print axioms generating
#print axioms weighted_exp
#print axioms mass_bounds
#print axioms sum_exists
#print axioms total_sandwich
end AdS5CFT4.Moduli.KKShock

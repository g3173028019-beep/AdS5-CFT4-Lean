import AdS5CFT4.SUSY.FreeCurrentTower
import AdS5CFT4.SUSY.FreeCurrentMonodromy

/-! # Failure of commuting the spin sum with Lorentzian continuation
In the genuine Gaussian four-scalar example the *whole* positive tower is
rational and has zero monodromy. Individual wound currents, however, are
not summable at any fixed 0<b<z<1. This is stronger than the growth of a
single isolated spin. No statement about interacting finite-coupling
chaos is obtained by Taylor series manipulation. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.FreeCurrents
open StressRegge PositiveBlock

def pref (z b:ℝ):=z*b/(z-b)
def sectorC (z b:ℂ):=z*b+z*b/((1-z)*(1-b))
def cir (r b t:ℝ)(i:ℕ):ℂ:=
  (weight (2*i):ℂ)*(path r t*b/(path r t-b))*
    ((A (2*i):ℂ)*w (path r t) (lift r t) (2*i)-(k (2*i) b:ℂ))
def size (z b:ℝ)(i:ℕ):=pref z b*(2*(4*i+1:ℝ))*pl (2/z-1) (2*i)

theorem at_real {z:ℝ}(p:0<z)(d:z<1)(l:ℕ):
    (A l:ℂ)*w z (log (1-z):ℝ) l=(k l z:ℂ):=by
  have n:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr p.ne'
  have h:‖(z:ℂ)‖<1:=by simpa [Complex.norm_real,abs_of_pos p] using d
  have K:=original h n l;unfold q Fg at K
  have T:=complex_series (h:=(l:ℝ)+1) (by positivity) p.le d
  push_cast at T
  have E:Complex.log (1-(z:ℂ))=(log (1-z):ℂ):=by exact_mod_cast (Complex.ofReal_log (show 0≤1-z by linarith)).symm
  rw [E,←T] at K;unfold k;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Apos l).ne'] at K;linear_combination -K

theorem first_sheet {z b:ℝ}(p:0<b)(a:b<z)(d:z<1):
    HasSum (cir (1-z) b 0) (sectorC z b):=by
  have Z:=p.trans a
  have H:=Complex.ofRealCLM.hasSum (full Z d p (a.trans d) a.ne')
  have J:((sector z b:ℝ):ℂ)=sectorC z b:=by unfold sector sectorC;push_cast;rfl
  change HasSum (fun i:ℕ↦((weight (2*i)*current (2*i) z b:ℝ):ℂ)) ((sector z b:ℝ):ℂ) at H
  rw [J] at H;apply H.congr_fun;intro i
  simp only [cir,(turns (1-z)).1,(turns (1-z)).2.2.1,Complex.ofReal_sub,Complex.ofReal_one,sub_sub_cancel,
    at_real Z d]
  unfold current;push_cast;ring

theorem rational_sheet (r b:ℝ):sectorC (path r (2*π)) b=sectorC (path r 0) b:=by rw [(turns r).1,(turns r).2.1]

theorem actual_jump {z b:ℝ}(p:0<b)(a:b<z)(d:z<1)(i:ℕ):
    cir (1-z) b (2*π) i-cir (1-z) b 0 i= -(2*(π:ℂ)*Complex.I)*(size z b i:ℂ):=by
  have Z:=p.trans a;have W:=cut (1-z) (2*i)
  unfold cir
  simp only [(turns (1-z)).1,(turns (1-z)).2.1,Complex.ofReal_sub,Complex.ofReal_one,sub_sub_cancel] at W ⊢
  have K:((weight (2*i):ℝ):ℂ)*(A (2*i):ℂ)=(2:ℂ)*(4*i+1):=by
    unfold weight;push_cast;field_simp [Complex.ofReal_ne_zero.mpr (Apos _).ne'];ring
  have P:=poly_real (2/z-1) (2*i);push_cast at P
  unfold size pref;push_cast;rw [P]
  linear_combination (weight (2*i):ℂ)*((z:ℂ)*b/(z-b))*(A (2*i):ℂ)*W-
    ((z:ℂ)*b/(z-b))*(2*(π:ℂ)*Complex.I)*pl (2/z-1) (2*i)*K

theorem grows {z b:ℝ}(p:0<b)(a:b<z)(d:z<1)(i:ℕ):
    4*π*pref z b*(4*i+1)≤‖cir (1-z) b (2*π) i-cir (1-z) b 0 i‖:=by
  rw [actual_jump p a d i,norm_mul,norm_neg,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pi_pos]
  have Z:=p.trans a;have A:0<pref z b:=div_pos (mul_pos Z p) (sub_pos.mpr a)
  have X:1≤2/z-1:=by apply le_sub_iff_add_le.mpr;apply (le_div_iff₀ Z).mpr;linarith
  have T:=(positive _ X (2*i)).1
  have S:0 ≤ size z b i:=by unfold size;exact mul_nonneg (by positivity) (by linarith)
  rw [abs_of_nonneg S];norm_num;unfold size
  nlinarith only [mul_nonneg (show 0≤4*π*pref z b*(4*(i:ℝ)+1) by positivity) (sub_nonneg.mpr T)]

theorem not_summable {z b:ℝ}(p:0<b)(a:b<z)(d:z<1):¬Summable (cir (1-z) b (2*π)):=by
  intro S
  have H:=(S.sub (first_sheet p a d).summable).tendsto_atTop_zero.norm
  have A:0<pref z b:=div_pos (mul_pos (p.trans a) p) (sub_pos.mpr a)
  have B:0<4*π*pref z b:=by positivity
  have V:=H.eventually_lt_const (show ‖(0:ℂ)‖<4*π*pref z b by simpa using B)
  obtain ⟨i, hi⟩:=V.exists
  have G:=grows p a d i
  change ‖cir (1-z) b (2*π) i-cir (1-z) b 0 i‖<_ at hi
  nlinarith only [G,hi,mul_nonneg B.le (show (0:ℝ)≤4*i by positivity)]

#print axioms first_sheet
#print axioms actual_jump
#print axioms not_summable
end AdS5CFT4.SUSY.FreeCurrents

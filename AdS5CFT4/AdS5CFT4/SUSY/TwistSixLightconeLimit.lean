import AdS5CFT4.SUSY.TwistSixSubleadingRow

/-! # A fixed-V asymptotic of the two complete nonlocal OPE shells
Use the physical four-dimensional two-variable waves of *both* twists,
not the primary series alone. Prove that the U³log²U coefficient after
subtracting the known first U²log²U term equals the calculated next
row. Higher twists are not assumed uniformly subleading for an
unspecified full QFT or an arbitrary infinite sum. -/
open Real Filter
open scoped Topology ENNReal
noncomputable section
namespace AdS5CFT4.SUSY.MixedCross
open MixedCut MixedRow MixedDesc PositiveBlock Blocks TwistFour OneLoopLC

def seed4 (z:ℝ):=(((gauss 4 4 8).sum (z:ℂ))).re
def sixWave (x y:ℝ)(i:ℕ):=singletWeight (2*i)*realWave ((2*i:ℕ)+5:ℝ) 4 x y/(x*y)^5

theorem seed_eq {z:ℝ}(p:0≤z)(h:z<1):seed4 z=series 4 z:=by
  have H:=complex_series (h:=(4:ℝ)) (by norm_num) p h;norm_num at H;exact (congrArg Complex.re H).symm
theorem seed_cont {z:ℝ}(p:0≤z)(h:z<1):ContinuousAt seed4 z:=by
  have D:‖(z:ℂ)‖ₑ<1:=by apply ENNReal.coe_lt_coe.mpr;change ‖(z:ℂ)‖<1;simpa [Complex.norm_real,abs_of_nonneg p] using h
  have K:=slope_deriv (gauss 4 4 8) (D.trans_le (gauss_radius 4 4 8 (by intro n t;have a:=congrArg Complex.re t;simp at a;linarith [Nat.cast_nonneg (α:=ℝ) n])))
  exact K.real_of_complex.continuousAt
theorem seed_zero:seed4 0=1:=by simp [seed4,gauss_normalization]

theorem sum_cont {α:Type*}{t:Filter α}{g:α→ℝ}{z:ℝ}(p:0≤z)(h:z<1)
    (T:Tendsto g t (𝓝 z))(G:∀ᶠ x in t,0≤g x):Tendsto (fun x↦sum6 (g x)) t (𝓝 (sum6 z)):=by
  let R:ℝ:=(z+1)/2
  have Z:z<R:=by dsimp [R];linarith
  have R1:R<1:=by dsimp [R];linarith
  have J:=((actual (p.trans Z.le) R1).2.summable.norm)
  have E:∀ᶠ x in t,g x<R:=T.eventually (gt_mem_nhds Z)
  have D:Tendsto (fun x↦∑'n:ℕ,(g x)^n*co n) t (𝓝 (∑'n:ℕ,z^n*co n)):=by
    apply tendsto_tsum_of_dominated_convergence (bound:=fun n↦‖R^n*co n‖) J
    · intro n;exact (T.pow n).mul_const _
    · filter_upwards [E,G] with x e a n
      rw [norm_mul,norm_mul];simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg a n),abs_of_nonneg (pow_nonneg (p.trans Z.le) n)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a e.le n) (abs_nonneg _)
  rw [←((actual p h).2.tsum_eq)];apply D.congr'
  filter_upwards [G,E] with x a e;exact (actual a (e.trans R1)).2.tsum_eq

theorem two_variable {x y:ℝ}(p:0<x)(h:x<1)(q:0<y)(s:y<1):
    HasSum (sixWave x y) ((x*sum6 x*seed4 y-y*sum6 y*seed4 x)/(x-y)):=by
  have A:=(((actual p.le h).1.hasSum.mul_left x).mul_right (seed4 y))
  have B:=(((actual q.le s).1.hasSum.mul_left y).mul_right (seed4 x))
  apply ((A.sub B).div_const (x-y)).congr_fun
  intro i;rw [seed_eq q.le s,seed_eq p.le h]
  unfold sixWave part realWave MixedRow.block collinear
  have K(t:ℝ):t^((2*i:ℕ)+5:ℝ)=t^(2*i)*t^5:=by
    rw [show ((2*i:ℕ):ℝ)+5=((2*i+5:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast,pow_add]
  rw [K x,K y,show y^(4:ℝ)=y^4 from Real.rpow_natCast y 4,show x^(4:ℝ)=x^4 from Real.rpow_natCast x 4]
  simp only [Pi.div_apply,Pi.sub_apply,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  rw [show 1+(2:ℝ)*i+4=2*i+5 by ring]
  field_simp [p.ne',q.ne'] <;>ring

theorem shell_limit {V:ℝ}(v:0<V)(h:V<1):Tendsto (fun b↦∑'i,sixWave (X V b) b i)
    (𝓝[>] 0) (𝓝 (sum6 (1-V))):=by
  let z:=1-V
  have Z:0<z:=sub_pos.mpr h
  have Z1:z<1:=by dsimp [z];linarith
  have Xl:Tendsto (X V) (𝓝[>] 0) (𝓝 z):=by simpa [X,z] using (xjet V).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have Yl:Tendsto (fun y:ℝ↦y) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have P:=range' v h
  have A:=sum_cont Z.le Z1 Xl (P.mono (fun _ e↦e.1.le))
  have B:=sum_cont (by norm_num:0≤(0:ℝ)) (by norm_num) Yl (by filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with b e;exact le_of_lt e)
  have F:=(seed_cont Z.le Z1).tendsto.comp Xl
  have G:=(seed_cont (by norm_num:0≤(0:ℝ)) (by norm_num)).tendsto.comp Yl
  have E:=(((Xl.mul A).mul G).sub ((Yl.mul B).mul F)).div (Xl.sub Yl) (by simpa using Z.ne')
  rw [seed_zero,zero_mul,zero_mul,sub_zero,mul_one,sub_zero,mul_div_cancel_left₀ _ Z.ne'] at E
  apply E.congr'
  filter_upwards [P,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with b p q
  exact (two_variable p.1 p.2.1 q (p.2.2.trans p.2.1)).tsum_eq.symm

/-- Sums include all descendants and all even spins in both shells.
The displayed quantity multiplies U³log²U in the reduced 2222 tensor. -/
theorem physical {V:ℝ}(v:0<V)(h:V<1):Tendsto
    (fun b↦((∑'i,full (X V b) b i)+(b*X V b)*(∑'i,sixWave (X V b) b i)-obs V)/(b*X V b))
    (𝓝[>] 0) (𝓝 (row2 V*log V^2+row1 V*log V+row0 V)):=by
  rw [←combined v h,add_comm (sum6 _)];apply ((descendants v h).add (shell_limit v h)).congr'
  filter_upwards [range' v h,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with b p q
  change 0<b at q;field_simp [p.1.ne',q.ne'];ring

#print axioms two_variable
#print axioms physical
end AdS5CFT4.SUSY.MixedCross

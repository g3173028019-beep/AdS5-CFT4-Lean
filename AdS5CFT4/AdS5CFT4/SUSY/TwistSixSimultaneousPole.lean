import AdS5CFT4.SUSY.TwistSixSubleadingRow
import AdS5CFT4.SUSY.OneLoopMellinTriple

/-! # Second full row of simultaneous one-loop AdS Mellin poles
From the twist-six OPE and all genuine twist-four descendants, extract
the V-series of the opposite double log. Directly verify the double
complex Gamma principal part at s=6,t=4+2n and compare the inferred
coefficient to the independent Alday–Zhou (3.14),(3.15) Mellin row. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.MixedCross
open OneLoopLC TwistFour

def bin7 (n:ℕ):ℝ:=(n+7).choose 7
def coefficients (n:ℕ):=12*(50*shifted bin7 3 n+313*shifted bin7 2 n+178*shifted bin7 1 n+5*bin7 n)
def pole (n:ℕ):ℝ:=8*(13*(n:ℝ)^3+75*n^2+105*n+25)/(5*(n+1:ℝ)*(n+2)*(n+3)*(n+4))
def read (n:ℕ)(C:ℝ):=C*((n+1:ℝ)*(n+2)*(n+3)*(n+4))^2/16

theorem series_poles {V:ℝ}(v:0<V)(h:V<1):HasSum (OneLoopLC.seq coefficients V) (row2 V):=by
  have B:HasSum (OneLoopLC.seq bin7 V) (1/(1-V)^8):=by
    apply (hasSum_choose_mul_geometric_of_norm_lt_one 7 (by rwa [Real.norm_eq_abs,abs_of_pos v])).congr_fun
    intro n;unfold bin7 OneLoopLC.seq;ring
  have K:=(((((translate B 3).mul_left 50).add ((translate B 2).mul_left 313)).add ((translate B 1).mul_left 178)).add (B.mul_left 5)).mul_left 12
  convert K using 1
  · funext n;unfold coefficients OneLoopLC.seq;ring
  · unfold row2;ring

theorem choose7 (n:ℕ):bin7 n=(n+1:ℝ)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)*(n+7)/5040:=by
  have E:bin7 n*5040*fac n=fac (n+7):=by unfold bin7 fac;rw [mul_right_comm];exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n 7
  rw [show n+7=n+6+1 by omega,fs (n+6),show n+6=n+5+1 by omega,fs (n+5),show n+5=n+4+1 by omega,fs (n+4),
    show n+4=n+3+1 by omega,fs (n+3),show n+3=n+2+1 by omega,fs (n+2),show n+2=n+1+1 by omega,fs (n+1),fs n] at E
  push_cast at E;apply mul_right_cancel₀ (fp n).ne';linear_combination E/5040

theorem read_pole (n:ℕ):read n (pole n)=coefficients n:=by
  by_cases h:3≤n
  · unfold coefficients shifted
    rw [if_pos h,if_pos (by omega:2≤n),if_pos (by omega:1≤n),choose7,choose7,choose7,choose7]
    rw [Nat.cast_sub h,Nat.cast_sub (by omega:2≤n),Nat.cast_sub (by omega:1≤n)]
    unfold read pole;push_cast;field_simp;ring
  · have p:n<3:=by omega
    interval_cases n <;>norm_num [read,pole,coefficients,shifted,bin7,Nat.choose]

theorem unique (n:ℕ)(C:ℝ):read n C=coefficients n ↔ C=pole n:=by
  rw [←read_pole];unfold read;constructor
  · intro h;apply mul_right_cancel₀ (show ((n+1:ℝ)*(n+2)*(n+3)*(n+4))^2≠0 by positivity);linarith only [h]
  · rintro rfl;rfl

def productPole (C:ℂ)(n:ℕ)(v:ℂ × ℂ):=v.1^3*v.2^3*
    (Complex.Gamma (-1-v.1)*Complex.Gamma (-(n:ℂ)-v.2)*Complex.Gamma (5+n+v.1+v.2))^2*
    (C/((2*v.1)*(2*v.2)))

theorem analytic_residue (C:ℂ)(n:ℕ):Tendsto (productPole C n) (hole ×ˢ hole)
    (𝓝 (C*((n+1:ℂ)*(n+2)*(n+3)*(n+4))^2/4)):=by
  have idx:Tendsto (fun t:ℂ↦t) hole (𝓝 0):=nhdsWithin_le_nhds
  have X:= idx.comp (tendsto_fst (f:=hole) (g:=hole))
  have Y:= idx.comp (tendsto_snd (f:=hole) (g:=hole))
  have E:Tendsto (fun p:ℂ × ℂ↦4+(n:ℂ)+p.1+p.2) (hole ×ˢ hole) (𝓝 (4+(n:ℂ))):=by simpa using (X.const_add (4+(n:ℂ))).add Y
  have F:Tendsto (fun p:ℂ × ℂ↦ -1-p.1) (hole ×ˢ hole) (𝓝 (-1)):=by simpa using X.const_sub (-1)
  have M:4+(n:ℂ)≠0:=by intro r;have k:=congrArg Complex.re r;simp at k;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have I:=((triple_limit C n).mul (E.pow 2)).div (F.pow 2) (by norm_num)
  have R:(C*((n+1:ℂ)*(n+2)*(n+3))^2/4)*(4+n)^2/(-1)^2=C*((n+1:ℂ)*(n+2)*(n+3)*(n+4))^2/4:=by ring
  rw [←R];apply I.congr'
  filter_upwards [E.eventually_ne M,F.eventually_ne (by norm_num:(-1:ℂ)≠0)] with p e f
  have L:Complex.Gamma (-p.1)=(-1-p.1)*Complex.Gamma (-1-p.1):=by rw [←Complex.Gamma_add_one _ f];congr 1;ring
  have G:Complex.Gamma (5+(n:ℂ)+p.1+p.2)=(4+n+p.1+p.2)*Complex.Gamma (4+n+p.1+p.2):=by rw [←Complex.Gamma_add_one _ e];congr 1;ring
  change triple C n p*(4+n+p.1+p.2)^2/(-1-p.1)^2=productPole C n p
  unfold triple productPole;rw [L,G];field_simp [f]

/-- Their sixth-degree symmetric polynomial at m=1, independently of
the unitarity computation. At n=0 its apparent 0/0 is fixed by the
independent position coefficient, not by an arbitrary prescription. -/
def az1 (t:ℝ):=32/5*(100*t+420*t^2+300*t^3+52*t^4)
theorem published {n:ℕ}(h:0<n):16*pole n=az1 n/((n:ℝ)*(n+1)*(n+2)*(n+3)*(n+4)):=by
  unfold az1 pole;have z:0<(n:ℝ):=by exact_mod_cast h
  field_simp [z.ne'];ring
theorem first_corner:pole 0=edge 1 ∧ pole 0=5/3:=by norm_num [pole,edge]

#print axioms unique
#print axioms analytic_residue
#print axioms published
end AdS5CFT4.SUSY.MixedCross

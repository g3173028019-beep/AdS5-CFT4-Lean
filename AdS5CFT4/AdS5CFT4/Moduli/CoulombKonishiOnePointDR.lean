import AdS5CFT4.Moduli.CoulombKonishiBareDR
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Moduli.CoulombKonishiOnePointDR
noncomputable section
local notation "γ" => Real.eulerMascheroniConstant
@[simp] lemma g10(a:ℝ):g1 a 0=1:=by simp [g1,Gamma_one]
@[simp] lemma g20(a:ℝ):g2 a 0=1:=by
 have A:=Gamma_nat_eq_factorial 1
 norm_num at A
 simpa [g2] using A
@[simp] lemma ex0(a:ℝ):ex a 0=1:=by simp [ex]
@[simp] lemma pref0:pref 0=1:=by norm_num [pref]
lemma g1_jet(a:ℝ):HasDerivAt (g1 a) (-γ*a) 0:=by
 have A:HasDerivAt (fun t:ℝ=>1+a*t) a 0:=by
   simpa only [id_eq,add_comm,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul a).const_add 1
 have B:HasDerivAt Gamma (-γ) ((fun t:ℝ=>1+a*t) 0):=by simpa only [mul_zero,add_zero] using Real.hasDerivAt_Gamma_one
 exact B.comp 0 A
lemma g2_jet(a:ℝ):HasDerivAt (g2 a) ((1-γ)*a) 0:=by
 have A:HasDerivAt (fun t:ℝ=>2+a*t) a 0:=by
   simpa only [id_eq,add_comm,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul a).const_add 2
 have G:HasDerivAt Gamma (1-γ) 2:=by
   have E:harmonic 1=1:=by norm_num [harmonic]
   simpa [E,sub_eq_add_neg,add_comm] using Real.hasDerivAt_Gamma_nat 1
 have B:HasDerivAt Gamma (1-γ) ((fun t:ℝ=>2+a*t) 0):=by simpa only [mul_zero,add_zero] using G
 exact B.comp 0 A
lemma ex_jet(a:ℝ):HasDerivAt (ex a) a 0:=by
 have A:HasDerivAt (fun t:ℝ=>a*t) a 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul a
 simpa only [ex,id_eq,mul_zero,exp_zero,one_mul,mul_one] using A.exp
lemma pref_jet:HasDerivAt pref (1/3) 0:=by
 convert ((hasDerivAt_id (0:ℝ)).div_const 3).const_add 1 using 1 <;> try rfl

@[simp] lemma H0(a:ℝ):H a 0=1:=by simp [H]
@[simp] lemma J0(b:ℝ):J b 0=1:=by simp [J]
theorem actual_H_jet(a:ℝ):HasDerivAt (H a) (4/3-γ+a) 0:=by
 have D:HasDerivAt (fun t:ℝ=>1-t) (-1) 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
 have P:=((pref_jet.mul (ex_jet a)).mul (g1_jet 1)).div D (by norm_num)
 unfold H
 apply P.congr_deriv
 simp only [pref0,ex0,g10,g20,mul_one,one_mul,sub_zero,one_pow,div_one,zero_add,add_zero]
 ring
theorem actual_J_jet(b:ℝ):HasDerivAt (J b) (4/3+γ+b) 0:=by
 have P:=((((pref_jet.mul (ex_jet b)).mul ((g1_jet 1).pow 2)).mul ((g1_jet (-1)).pow 2)).mul (g2_jet (-3)))
 have Q:=(g1_jet 2).mul ((g2_jet (-2)).pow 2)
 have A:=P.div Q (by simp)
 unfold J
 apply A.congr_deriv
 simp only [pref0,ex0,g10,g20,mul_one,one_mul,sub_zero,one_pow,div_one,zero_add,add_zero]
 ring

def finitePart(v x t:ℝ):ℝ:= (J (log (π*x^2)) t-H (log (4*π/v^2)) t)/(2*t)-log x

theorem actual_finite_limit {v x:ℝ}(hv:0<v)(hx:0<x):
 Tendsto (finitePart v x) (𝓝[>] 0) (𝓝 (γ+log (v/2))):=by
 have D:HasDerivAt (fun t=>J (log (π*x^2)) t-H (log (4*π/v^2)) t) ((4/3+γ+log (π*x^2))-(4/3-γ+log (4*π/v^2))) 0:=(actual_J_jet _).sub (actual_H_jet _)
 have L:=((D.tendsto_slope_zero_right).const_mul (1/2)).sub_const (log x)
 have E1:log (π*x^2)=log π+2*log x:=by rw [Real.log_mul Real.pi_ne_zero (by positivity),Real.log_pow];norm_num
 have E2:log (4*π/v^2)=2*log 2+log π-2*log v:=by
   rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num: (4:ℝ)≠0) Real.pi_ne_zero,show (4:ℝ)=2^2 by norm_num,Real.log_pow,Real.log_pow];norm_num
 rw [E1,E2] at L
 rw [Real.log_div hv.ne' (by norm_num: (2:ℝ)≠0)]
 have E:1/2*((4/3+γ+(log π+2*log x))-(4/3-γ+(2*log 2+log π-2*log v)))-log x=γ+(log v-log 2):=by ring
 rw [E] at L
 apply L.congr'
 filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
 simp only [finitePart,E1,E2,zero_add,J0,H0,sub_self,sub_zero,smul_eq_mul]
 ring

/-- Source selected relative diagram weights −γ_K H/(2ε), −γ_K J/ε
and canonical tree normalization. Linear-in-λ correction only. -/
theorem physical_coefficient{lam:ℝ}(hl:0<lam)(v:ℝ):
 (4*π^2/(sqrt 3*lam))*(3*lam/(4*π^2))*(γ+log (v/2))=sqrt 3*(γ+log (v/2)):=by
 have S:0<sqrt (3:ℝ):=by positivity
 have Q:(sqrt (3:ℝ))^2=3:=Real.sq_sqrt (by norm_num)
 have C:(4*π^2/(sqrt 3*lam))*(3*lam/(4*π^2))=sqrt 3:=by
   field_simp [S.ne',hl.ne',Real.pi_ne_zero] <;> nlinarith only [Q]
 rw [C]
#print axioms actual_tadpole_heat
#print axioms actual_tadpole_pole
#print axioms actual_vacuum_pole
#print axioms actual_H_jet
#print axioms actual_J_jet
#print axioms actual_finite_limit
#print axioms physical_coefficient
end
end AdS5CFT4.Moduli.CoulombKonishiOnePointDR

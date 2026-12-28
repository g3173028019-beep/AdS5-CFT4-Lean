import AdS5CFT4.SUSY.GluonFiniteColor
/-! Actual finite-color noncompact maximal-helicity gluonic
length-four, two total derivative block. Six real polynomials,
identical cut geometry to the scalar sector but different
measured spin transitions. Terms proportional to 1/N join or
split literal color traces, not perturbation of a planar basis. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.GluonCollinear
open SL2Finite
set_option backward.isDefEq.respectTransparency false
variable {A:Type*}[AddCommGroup A][Module ℂ A]
lemma gs00(f:Fin 3→Fin 3→A):gs 0 0 f=(3:ℂ) • f 0 0:=by
 norm_num [gs,density_read,tableRat,Fin.sum_univ_three]
lemma gs01(f:Fin 3→Fin 3→A):gs 0 1 f=(10/3:ℂ) • f 0 1-(1/3:ℂ) • f 1 0:=by
 norm_num [gs,density_read,tableRat,Fin.sum_univ_three];module
lemma gs10(f:Fin 3→Fin 3→A):gs 1 0 f=(10/3:ℂ) • f 1 0-(1/3:ℂ) • f 0 1:=by
 norm_num [gs,density_read,tableRat,Fin.sum_univ_three];module
lemma gs02(f:Fin 3→Fin 3→A):gs 0 2 f=(43/12:ℂ) • f 0 2-(1/3:ℂ) • f 1 1-(1/12:ℂ) • f 2 0:=by
 norm_num [gs,density_read,tableRat,Fin.sum_univ_three];module
lemma gs20(f:Fin 3→Fin 3→A):gs 2 0 f=(43/12:ℂ) • f 2 0-(1/3:ℂ) • f 1 1-(1/12:ℂ) • f 0 2:=by
 norm_num [gs,density_read,tableRat,Fin.sum_univ_three];module
lemma gs11(f:Fin 3→Fin 3→A):gs 1 1 f=(11/3:ℂ) • f 1 1-(1/2:ℂ) • f 0 2-(1/2:ℂ) • f 2 0:=by
 norm_num [gs,density_read,tableRat,Fin.sum_univ_three];module
lemma gj_last{N:ℕ}(i j k l:Fin 3):
 gj (N:=N) i j (S k*S l) 1=gj j i 1 (S k*S l):=gj_flip _ _ _ _
theorem Hg_SA{N:ℕ}(hN:0<N):
 Hg (SA N)=(13:ℂ) • SA N-(2/3:ℂ) • SB N+(2/(3*(N:ℂ))) • (DC N-DB N):=by
 change Hg (T4 N 0 0 0 2)=_
 rw [Hg_single]
 simp only [gj_last]
 simp only [gj,gs00,gs01,gs10,gs02,gs20,gs11,split_adj hN,split_sep hN,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
theorem Hg_SB{N:ℕ}(hN:0<N):
 Hg (SB N)=(40/3:ℂ) • SB N-SA N-(2/3:ℂ) • SC N+
 (2/(3*(N:ℂ))) • DB N-(1/(N:ℂ)) • DA N:=by
 change Hg (T4 N 0 0 1 1)=_
 rw [Hg_single]
 simp only [gj_last]
 simp only [gj,gs00,gs01,gs10,gs02,gs20,gs11,split_adj hN,split_sep hN,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
theorem Hg_SC{N:ℕ}(hN:0<N):
 Hg (SC N)=(40/3:ℂ) • SC N-(4/3:ℂ) • SB N+
 (2/(N:ℂ)) • DA N-(4/(3*(N:ℂ))) • DC N:=by
 change Hg (T4 N 0 1 0 1)=_
 rw [Hg_single]
 simp only [gj_last]
 simp only [gj,gs00,gs01,gs10,gs02,gs20,gs11,split_adj hN,split_sep hN,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
theorem Hg_DA{N:ℕ}(hN:0<N):
 Hg (DA N)=(13:ℂ) • DA N-(2/3:ℂ) • DB N+(4/(3*(N:ℂ))) • (SC N-SB N):=by
 change Hg (T22 N 0 0 0 2)=_
 rw [Hg_double hN]
 simp only [gcut22,gj,gk,gs00,gs01,gs10,gs02,gs20,gs11,split_pair hN,join_4,
   mul_sub,sub_mul,add_mul,mul_add,zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,pair_product,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
theorem Hg_DB{N:ℕ}(hN:0<N):
 Hg (DB N)=(40/3:ℂ) • DB N-(2:ℂ) • DA N+(8/(3*(N:ℂ))) • (SB N-SC N):=by
 change Hg (T22 N 0 0 1 1)=_
 rw [Hg_double hN]
 simp only [gcut22,gj,gk,gs00,gs01,gs10,gs02,gs20,gs11,split_pair hN,join_4,
   mul_sub,sub_mul,add_mul,mul_add,zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,pair_product,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
theorem Hg_DC{N:ℕ}(hN:0<N):Hg (DC N)=(12:ℂ) • DC N:=by
 change Hg (T22 N 0 1 0 1)=_
 rw [Hg_double hN]
 simp only [gcut22,gj,gk,gs00,gs01,gs10,gs02,gs20,gs11,split_pair hN,join_4,
   mul_sub,sub_mul,add_mul,mul_add,zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,pair_product,
   a20,a200,a2000,b0110,b1100,b1001,c1010,dA20,dA02,dA2000,dB1100,dC0110,dC1001,dC1010,
   sa_read,sb_read,sc_read,da_read,db_read,dc_read]
 have N0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [N0]<;>ring
#print axioms Hg_SA
#print axioms Hg_SB
#print axioms Hg_SC
#print axioms Hg_DA
#print axioms Hg_DB
#print axioms Hg_DC
end AdS5CFT4.SUSY.GluonCollinear

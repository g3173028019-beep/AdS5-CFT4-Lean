import AdS5CFT4.Moduli.D3ShellMean
import AdS5CFT4.Moduli.TenRTGraphRankOne
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Classical fixed Cartesian radial regulator for D3 multi-centre half-space RT.
Constant dilaton convention: physical G10=8π^6 g_s² α'^4 and Q per unit D3=4π g_s α'^2.
On a static slice, actual graph x1=s(x2,x3,Y) has diagonal base + one normal rank-one perturbation. Per planar area the physical wrapped plane volume is the polar measure r^5 dr dΩ on R^6. The actual sphere measure and singular Green average are imported. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.PlaneEntropy
open Real Matrix Finset Set MeasureTheory Metric Shell
open scoped BigOperators Matrix Interval InnerProductSpace
abbrev I:=Fin 2 ⊕ Fin 6
def base (h:ℝ):I→ℝ:=Sum.elim (fun _:Fin 2=>(sqrt h)⁻¹) (fun _:Fin 6=>sqrt h)
def tangent (p:I→ℝ)(i:I):Fin 1⊕I→ℝ:=Sum.elim (fun _=>p i) (fun j=>if i=j then 1 else 0)
def ambient (h:ℝ):Fin 1⊕I→ℝ:=Sum.elim (fun _=>(sqrt h)⁻¹) (base h)
def gram (h:ℝ)(p:I→ℝ):Matrix I I ℝ:=fun i j=>∑k:Fin 1⊕I,ambient h k*tangent p i k*tangent p j k
lemma actual_gram (h:ℝ)(p:I→ℝ):gram h p=TenRT.rankGram (base h) p (sqrt h)⁻¹:=by
 ext i j
 rw [gram,Fintype.sum_sum_type]
 by_cases e:i=j
 · subst j;simp [ambient,tangent,TenRT.rankGram,Matrix.diagonal_apply,Matrix.vecMulVec_apply,ite_mul,mul_ite];ring
 · simp [ambient,tangent,TenRT.rankGram,Matrix.diagonal_apply,Matrix.vecMulVec_apply,ite_mul,mul_ite,e];ring
lemma base_pos {h:ℝ}(hp:0<h)(i:I):0<base h i:=by cases i <;> simp [base,sqrt_pos.mpr hp]
lemma base_prod {h:ℝ}(hp:0<h):(∏i:I,base h i)=h^2:=by
 rw [Fintype.prod_sum_type]
 simp only [base,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,inv_pow]
 have Z:sqrt h≠0:=(sqrt_pos.mpr hp).ne'
 calc
  _=(sqrt h)^4:=by field_simp [Z] <;> ring
  _=_:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hp.le]
lemma gradient_term {h:ℝ}(hp:0<h)(p:I→ℝ):
 (sqrt h)⁻¹*(∑i:I,p i^2/base h i)=(∑i:Fin 2,p (.inl i)^2)+(∑i:Fin 6,p (.inr i)^2)/h:=by
 rw [Fintype.sum_sum_type]
 simp only [base,Sum.elim_inl,Sum.elim_inr,div_inv_eq_mul,←Finset.sum_mul,←Finset.sum_div]
 have Z:sqrt h≠0:=(sqrt_pos.mpr hp).ne'
 field_simp [Z,hp.ne']
 ring_nf
 rw [sq_sqrt hp.le]
 <;>ring
def density (h:ℝ)(p:I→ℝ):ℝ:=sqrt (gram h p).det
theorem actual_density {h:ℝ}(hp:0<h)(p:I→ℝ):
 density h p=h*sqrt (1+(∑i:Fin 2,p (.inl i)^2)+(∑i:Fin 6,p (.inr i)^2)/h):=by
 rw [density,actual_gram,TenRT.rank_det _ _ _ (fun i=>(base_pos hp i).ne'),base_prod hp,gradient_term hp]
 rw [sqrt_mul (sq_nonneg h),sqrt_sq hp.le]
 congr 1 <;>ring
theorem pointwise_plane_least {h:ℝ}(hp:0<h)(p:I→ℝ):h≤density h p:=by
 rw [actual_density hp]
 have S:1≤sqrt (1+(∑i:Fin 2,p (.inl i)^2)+(∑i:Fin 6,p (.inr i)^2)/h):=by
  rw [←sqrt_one];apply sqrt_le_sqrt
  have A:0≤∑i:Fin 2,p (.inl i)^2:=sum_nonneg fun _ _=>sq_nonneg _
  have B:0≤(∑i:Fin 6,p (.inr i)^2)/h:=div_nonneg (sum_nonneg fun _ _=>sq_nonneg _) hp.le
  linarith
 simpa using mul_le_mul_of_nonneg_left S hp.le
lemma plane_density {h:ℝ}(hp:0<h):density h 0=h:=by simp [actual_density hp]
theorem measured_graph_min {X:Type*}[MeasurableSpace X](μ:Measure X)(H:X→ℝ)(p:X→I→ℝ)
 (hp:∀ᵐ x ∂μ,0<H x)(hI:Integrable H μ)(gI:Integrable (fun x=>density (H x) (p x)) μ):
 (∫x,H x ∂μ)≤∫x,density (H x) (p x) ∂μ:=integral_mono_ae hI gI (hp.mono fun x hx=>pointwise_plane_least hx _)

def radial (a r:ℝ):ℝ:=if a=0 then r else r^5/(max r a)^4
lemma radial_eq {a r:ℝ}(a0:0≤a)(r0:0≤r):radial a r=r^5/(max r a)^4:=by
 by_cases z:a=0
 · subst a;simp only [radial,if_pos rfl,max_eq_left r0]
   by_cases h:r=0
   · simp [h]
   · rw [show r^5=r*r^4 by ring,mul_div_cancel_right₀ _ (pow_ne_zero _ h)];simp
 · simp [radial,z]
lemma radial_cont {a:ℝ}(a0:0≤a):Continuous (radial a):=by
 by_cases z:a=0
 · subst a;have E:radial 0=(fun r:ℝ=>r):=by funext r;simp [radial]
   rw [E];exact continuous_id
 · have E:radial a=(fun r:ℝ=>r^5/(max r a)^4):=by funext r;simp [radial,z]
   rw [E]
   apply (show Continuous (fun r:ℝ=>r^5) by fun_prop).div (show Continuous (fun r:ℝ=>(max r a)^4) by fun_prop)
   intro r;exact pow_ne_zero _ ((lt_of_le_of_ne a0 (Ne.symm z)).trans_le (le_max_right r a)).ne'
theorem actual_radial_area {a R:ℝ}(a0:0≤a)(aR:a≤R):
 (∫r in 0..R,radial a r)=R^2/2-a^2/3:=by
 by_cases z:a=0
 · subst a
   simpa [radial] using (integral_pow (a:=0) (b:=R) (n:=1))
 have ap:0<a:=lt_of_le_of_ne a0 (Ne.symm z)
 have C:=radial_cont a0
 rw [←intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=a) (c:=R) (C.intervalIntegrable _ _) (C.intervalIntegrable _ _)]
 have L:(∫ r in 0..a,radial a r)=a^2/6:=by
  calc
   _=∫r in 0..a,r^5/a^4:=by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr':r∈Icc 0 a:=by simpa [uIcc_of_le a0] using hr
    simp [radial,z,max_eq_right hr'.2]
   _=_:=by rw [intervalIntegral.integral_div,integral_pow];norm_num;field_simp [z] <;> ring
 have U:(∫r in a..R,radial a r)=(R^2-a^2)/2:=by
  calc
   _=∫r in a..R,r:=by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr':r∈Icc a R:=by simpa [uIcc_of_le aR] using hr
    simp only [radial,if_neg z,max_eq_left hr'.1]
    field_simp [(ap.trans_le hr'.1).ne'] <;>ring
   _=_:=by simpa using (integral_pow (a:=a) (b:=R) (n:=1))
 rw [L,U];ring

def cutArea {K:ℕ}(R:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ):ℝ:=∫r in 0..R,r^5*(∫ω:FiveSphere,multiWarp 0 P Q (r • ω.val) ∂sphereMeasure)
theorem actual_cut_area {K:ℕ}{R:ℝ}(R0:0≤R)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(enc:∀i,‖P i‖≤R):
 cutArea R P Q=π^3*∑i:Fin K,Q i*(R^2/2-‖P i‖^2/3):=by
 have E:EqOn (fun r=>r^5*(∫ω:FiveSphere,multiWarp 0 P Q (r • ω.val) ∂sphereMeasure)) (fun r=>π^3*∑i:Fin K,Q i*radial ‖P i‖ r) (Icc 0 R):=by
  intro r hr
  by_cases z:r=0
  · subst r;simp [radial]
  have rp:0<r:=lt_of_le_of_ne hr.1 (Ne.symm z)
  change r^5*(∫ω:FiveSphere,multiWarp 0 P Q (r • ω.val) ∂sphereMeasure)=π^3*∑i:Fin K,Q i*radial ‖P i‖ r
  rw [(actual_multicentre_shell_mean 0 P Q rp).2,zero_add]
  calc
   _=π^3*(r^5*∑i:Fin K,Q i/(max r ‖P i‖)^4):=by ring
   _=_:=by
    rw [mul_sum];congr 1;apply sum_congr rfl;intro i _
    rw [radial_eq (norm_nonneg _) rp.le];ring
 unfold cutArea
 rw [intervalIntegral.integral_congr (by simpa [uIcc_of_le R0] using E),intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
 · simp_rw [intervalIntegral.integral_const_mul,actual_radial_area (norm_nonneg _) (enc _)]
 · intro i _;exact ((radial_cont (norm_nonneg (P i))).const_mul (Q i)).intervalIntegrable _ _

def areaDeficit {K:ℕ}(R:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ):ℝ:=cutArea R P Q-cutArea R (fun _=>0) Q
theorem actual_area_deficit {K:ℕ}{R:ℝ}(R0:0≤R)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(enc:∀i,‖P i‖≤R):
 areaDeficit R P Q=-(π^3/3)*(∑i:Fin K,Q i*‖P i‖^2):=by
 rw [areaDeficit,actual_cut_area R0 P Q enc,actual_cut_area R0 (fun _=>0) Q (by simpa using fun _:Fin K=>R0)]
 simp only [norm_zero,zero_pow (by decide:2≠0),zero_div,sub_zero]
 rw [←mul_sub,←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
 apply sum_congr rfl;intro i _;ring

lemma centered_pairs {N:ℕ}(P:Fin N→D3Transverse)(center:∑i,P i=0):
 (∑i:Fin N,∑j:Fin N,‖P i-P j‖^2)=2*(N:ℝ)*(∑i:Fin N,‖P i‖^2):=by
 have J(i:Fin N):∑j:Fin N,inner ℝ (P i) (P j)=0:=by rw [←inner_sum,center,inner_zero_right]
 have E(i:Fin N):(∑j:Fin N,‖P i-P j‖^2)=(N:ℝ)*‖P i‖^2+∑j:Fin N,‖P j‖^2:=by
  simp_rw [norm_sub_sq_real]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,J,mul_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 simp_rw [E]
 rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 ring

def Wmass {N:ℕ}(α:ℝ)(P:Fin N→D3Transverse)(i j:Fin N):ℝ:=‖P i-P j‖/(2*π*α)
def unitQ (gs α:ℝ):ℝ:=4*π*gs*α^2
def G10 (gs α:ℝ):ℝ:=8*π^6*gs^2*α^4
/-- Every physical unit D3 color is listed separately, including coincident colours. The original F1 W mass normalization, RR charge and G10 conventions are supplied classical inputs. -/
theorem actual_entropy_mass_read {N:ℕ}(Np:0<N){R α gs:ℝ}(R0:0≤R)(ap:0<α)(gp:0<gs)(P:Fin N→D3Transverse)(center:∑i,P i=0)(enc:∀i,‖P i‖≤R):
 areaDeficit R P (fun _=>unitQ gs α)/(4*G10 gs α)=-(∑i:Fin N,∑j:Fin N,Wmass α P i j^2)/(12*gs*(N:ℝ)):=by
 have nn:(N:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt Np
 rw [actual_area_deficit R0 P _ enc]
 simp_rw [Wmass,div_pow,←Finset.sum_div]
 rw [centered_pairs P center,←Finset.mul_sum]
 unfold unitQ G10
 field_simp [Real.pi_ne_zero,ap.ne',gp.ne',nn]
 ring
#print axioms actual_gram
#print axioms actual_density
#print axioms measured_graph_min
#print axioms actual_cut_area
#print axioms actual_area_deficit
#print axioms actual_entropy_mass_read
end AdS5CFT4.Moduli.Multi.PlaneEntropy

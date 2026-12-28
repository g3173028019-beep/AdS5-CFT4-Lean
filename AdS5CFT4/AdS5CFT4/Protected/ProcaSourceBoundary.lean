import AdS5CFT4.Protected.ProcaSourceEquation
import AdS5CFT4.Protected.ProcaSourceMass
import AdS5CFT4.Protected.MaxwellSourceBoundary
/-! Real boundary source and separated flux of a massive vector.
For Δ=n+3 the non-normalizable lower-index branch is z^(−n);
the Wronskian uses this branch (not the naive unrenormalized F/z).
The measured coefficient is (2Δ−4) CΔ, including the BF-independent
p=2 Maxwell normalization C₃. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ProcaSource
open Real MeasureTheory Filter Set VectorExchange MaxwellSource
open scoped Topology
def lens(n:ℕ)(z:ℝ)(u a:E4)(i j:Idx):ℝ:=source n (normC (n+3)) (coord 0 a) i.succ (coord z u) j.succ
lemma dilation(n:ℕ){z:ℝ}(hz:0<z)(u a:E4)(i j:Idx):
 z^n*lens n z u a i j=z⁻¹^4*profile (n+3) i j (z⁻¹ • (u-a)):=by
 have D:0<z^2+‖u-a‖^2:=by positivity
 have H:0<1+z⁻¹^2*‖u-a‖^2:=by positivity
 have e:1+(z⁻¹*‖u-a‖)^2=(z^2+‖u-a‖^2)/z^2:=by field_simp [hz.ne'] <;> ring
 unfold lens source scale MaxwellSource.source num profile moment MaxwellSource.scalar eta
 simp only [coord0,coordS,qcoord,sub_zero,del,Fin.succ_inj,dist_eq_norm,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hz).le]
 rw [e];simp only [pow_add,div_pow]
 by_cases h:i=j
 · subst j;simp;field_simp [hz.ne',D.ne'] <;>ring
 · simp [h,Ne.symm h];field_simp [hz.ne',D.ne'] <;>ring
lemma convolve(n:ℕ){z:ℝ}(hz:0<z)(x:E4)(i j:Idx)(f:E4→ℝ):
 (∫ a:E4,z^n*lens n z x a i j*f a)=(∫ v:E4,profile (n+3) i j v*f (x-z • v)):=by
 let F:=fun v:E4=>profile (n+3) i j v*f (x-z • v)
 have e (a:E4):z^n*lens n z x a i j*f a=z⁻¹^4*F (z⁻¹ • (x-a)):=by
   rw [dilation n hz];unfold F;rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul,sub_sub_cancel];ring
 simp_rw [e];rw [integral_const_mul,integral_sub_left_eq_self (fun v=>F (z⁻¹ • v)) volume x,
     Measure.integral_comp_inv_smul_of_nonneg volume F hz.le,show Module.finrank ℝ E4=4 by simp [E4,E],smul_eq_mul]
 field_simp [hz.ne'] <;> rfl
theorem identified_source(n:ℕ)(x:E4)(i j:Idx){f:E4→ℝ}(h:Continuous f){M:ℝ}(bd:∀ u,‖f u‖≤M):
 Tendsto (fun z=>∫ a:E4,z^n*lens n z x a i j*f a) (𝓝[>] (0:ℝ)) (𝓝 (eta i j*f x)):=by
 have hp:2<((n+3:ℕ):ℝ):=by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
 have C:Continuous (fun z:ℝ=>∫ v:E4,profile (n+3) i j v*f (x-z • v)):=by
   apply continuous_iff_continuousAt.mpr
   intro z
   apply continuousAt_of_dominated (bound:=fun v=>‖profile (n+3) i j v‖*M)
   · exact Eventually.of_forall fun t=>(profileL1 hp i j).aestronglyMeasurable.mul (h.comp (by fun_prop:Continuous (fun v:E4=>x-t • v))).aestronglyMeasurable
   · exact Eventually.of_forall fun t=>Eventually.of_forall fun v=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)
   · exact (profileL1 hp i j).norm.mul_const M
   · exact Eventually.of_forall fun v=>by fun_prop
 have V:(∫ v:E4,profile (n+3) i j v*f (x-(0:ℝ) • v))=eta i j*f x:=by simp only [zero_smul,sub_zero,integral_mul_const,tensor_source_mass hp]
 rw [←V];apply (C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz;exact (convolve n hz x i j f).symm

def wronskian(n:ℕ)(C:ℝ)(a:V)(i:Five)(p:V)(j:Five):ℝ:=
 ((p 0)^n)⁻¹*(curl n C a i p 0 j/p 0)+(n:ℝ)*source n C a i p j/(p 0)^(n+2)
def smoothWr(n:ℕ)(C:ℝ)(a:V)(i:Five)(p:V)(j:Five):ℝ:=
 C*(((n:ℝ)+2)*numerF p a 0 j i+(n:ℝ)*num p a j i)/(Q p a)^(n+4)
lemma genuineWr(n:ℕ){p a:V}(hz:0<p 0)(ha:a 0=0)(C:ℝ)(i j:Five):
 wronskian n C a i p j=smoothWr n C a i p j:=by
 rw [wronskian,measured_curl n hz ha]
 unfold flux source scale MaxwellSource.source fluxDensity smoothWr
 simp only [pow_add,div_pow]
 field_simp [hz.ne',(qpos hz ha).ne'] <;>ring
def inversionTensor(u a:E4)(i j:Idx):ℝ:=eta i j-2*(u i-a i)*(u j-a j)/dist u a^2
def response(n:ℕ):ℝ:=2*((n:ℝ)+1)*normC (n+3)
theorem canonical_two_point(n:ℕ){u a:E4}(d:u≠a)(i j:Idx):
 Tendsto (fun z=>wronskian n (normC (n+3)) (coord 0 a) i.succ (coord z u) j.succ)
 (𝓝[>] (0:ℝ)) (𝓝 (response n*inversionTensor u a i j/(dist u a)^(2*(n+3)))):=by
 let S:=fun z:ℝ=>smoothWr n (normC (n+3)) (coord 0 a) i.succ (coord z u) j.succ
 have D:0<dist u a^2:=sq_pos_of_pos (dist_pos.mpr d)
 have C:ContinuousAt S 0:=by
   unfold S smoothWr numerF num det2 mix y0
   simp only [Pi.sub_apply,coord0,coordS,qcoord,sub_zero]
   fun_prop (disch:=first | simpa using pow_ne_zero (n+4) D.ne' | positivity)
 have V:S 0=response n*inversionTensor u a i j/(dist u a)^(2*(n+3)):=by
   unfold S smoothWr numerF num det2 y0 mix response inversionTensor eta
   simp only [Pi.sub_apply,coord0,coordS,qcoord,sub_zero,zero_pow (by norm_num:2≠0),zero_add,zero_mul,del,Fin.succ_ne_zero,Fin.succ_inj]
   have e:(dist u a^2)^(n+4)=(dist u a)^(2*(n+3))*dist u a^2:=by
     rw [←pow_mul,←pow_add];congr 1 <;>omega
   rw [e]
   by_cases H:i=j
   · subst j;simp;field_simp [(dist_pos.mpr d).ne'] <;>ring
   · simp [H,Ne.symm H];field_simp [(dist_pos.mpr d).ne'] <;>ring
 rw [←V];apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 exact (genuineWr n (by simpa [coord0] using hz) (coord0 0 a) _ _ _).symm
end AdS5CFT4.Protected.Witten.ProcaSource
#print axioms AdS5CFT4.Protected.Witten.ProcaSource.identified_source
#print axioms AdS5CFT4.Protected.Witten.ProcaSource.canonical_two_point

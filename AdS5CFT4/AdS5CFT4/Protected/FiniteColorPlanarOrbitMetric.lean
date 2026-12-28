import AdS5CFT4.Protected.FiniteColorPlanarScalarMeasure
import AdS5CFT4.Protected.MultiFlavorRepeatedGramWindow
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv
open AdS5CFT4.SUSY.FullMixed (Label gram gram_positive gram_sub_left gram_sub_right gram_zero_left)
open scoped Classical BigOperators
variable {F:Type*}[Fintype F] {n K:ℕ}
lemma actual_average_fixed(f:Fin n→F)(v:P n→ℂ)(I:orbitInvariant f v):orbitAverage f v=v:=by
 have NZ:(Fintype.card (Stab f):ℂ)≠0:=by exact_mod_cast (Fintype.card_pos (α:=Stab f)).ne'
 funext s;unfold orbitAverage;have E(p:Stab f):v (orbitConj p.val s)=v s:=I p s; simp_rw [E]
 rw [sum_const,nsmul_eq_mul,card_univ,←mul_assoc,inv_mul_cancel₀ NZ,one_mul]
lemma scalar_orbit_average_point(f:Fin n→F)(v:P n→ℂ)(s:P n):‖orbitAverage f v s‖^2≤(∑p:Stab f,‖v (orbitConj p.val s)‖^2)/(Fintype.card (Stab f):ℝ):=by
 have hc:0<(Fintype.card (Stab f):ℝ):=by exact_mod_cast Fintype.card_pos (α:=Stab f)
 have H:‖∑p:Stab f,v (orbitConj p.val s)‖^2≤(Fintype.card (Stab f):ℝ)*∑p:Stab f,‖v (orbitConj p.val s)‖^2:=by
   calc _≤(∑p:Stab f,‖v (orbitConj p.val s)‖)^2:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _≤_:=by simpa [nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq (univ:Finset (Stab f)) (fun _=>(1:ℝ)) (fun p=>‖v (orbitConj p.val s)‖)
 unfold orbitAverage
 rw [norm_mul,norm_inv,Complex.norm_natCast,mul_pow,inv_pow]
 calc _≤((Fintype.card (Stab f):ℝ)^2)⁻¹*((Fintype.card (Stab f):ℝ)*∑p:Stab f,‖v (orbitConj p.val s)‖^2):=mul_le_mul_of_nonneg_left H (by positivity)
      _=_:=by field_simp [hc.ne'] <;>ring
theorem actual_orbit_average_contraction(f:Fin n→F)(v:P n→ℂ):eNormSq (orbitAverage f v)≤eNormSq v:=by
 have hc:0<(Fintype.card (Stab f):ℝ):=by exact_mod_cast Fintype.card_pos (α:=Stab f)
 unfold eNormSq
 calc _≤∑s:P n,(∑p:Stab f,‖v (orbitConj p.val s)‖^2)/(Fintype.card (Stab f):ℝ):=sum_le_sum (fun s _=>scalar_orbit_average_point f v s)
      _=(∑p:Stab f,∑s:P n,‖v (orbitConj p.val s)‖^2)/(Fintype.card (Stab f):ℝ):=by rw [←sum_div,sum_comm]
      _=_:=by
        have E(p:Stab f):(∑s:P n,‖v (orbitConj p.val s)‖^2)=∑s:P n,‖v s‖^2:=Equiv.sum_comp (orbitConj p.val) (fun s=>‖v s‖^2)
        simp_rw [E];rw [sum_const,nsmul_eq_mul,card_univ];field_simp [hc.ne'] <;>ring
theorem actual_scalar_fock_average(N:ℕ)(a:Fin n→Label K 0)(v:P n→ℂ):scalarFockPacket N a (orbitAverage a v)=scalarFockPacket N a v:=by
 have Z:gram (scalarFockPacket N a (orbitAverage a v)-scalarFockPacket N a v) (scalarFockPacket N a (orbitAverage a v)-scalarFockPacket N a v)=0:=by
   simp only [gram_sub_left,gram_sub_right,actual_scalar_fock_packet,actual_average_packet,sub_self]
 by_contra H
 have Q:=gram_positive _ (sub_ne_zero.mpr H)
 rw [Z] at Q;norm_num at Q
def physicalOrbitNormSq(N:ℕ)(a:Fin n→Label K 0)(v:P n→ℂ):ℝ:=(gram (scalarFockPacket N a v) (scalarFockPacket N a v)).re
lemma physicalOrbit_real(N:ℕ)(a:Fin n→Label K 0)(v:P n→ℂ):(physicalOrbitNormSq N a v:ℂ)=gram (scalarFockPacket N a v) (scalarFockPacket N a v):=by
 unfold physicalOrbitNormSq
 simp only [actual_scalar_fock_packet,Gaussian.inner_norm,Complex.ofReal_re]
theorem actual_physical_orbit_bounds{N:ℕ}(hN:0<N)(a:Fin n→Label K 0)(v:P n→ℂ):
 (2-rowRatio N n)*planarOrbitSq a v≤physicalOrbitNormSq N a v/(N:ℝ)^n ∧ physicalOrbitNormSq N a v/(N:ℝ)^n≤rowRatio N n*planarOrbitSq a v:=by
 have B:=actual_uniform_gram hN a (actual_repeated_Sewasured N a) v
 rw [←actual_scalar_fock_packet N a v v] at B
 have E:gram (scalarFockPacket N a v) (scalarFockPacket N a v)/(N:ℂ)^n-(planarOrbitSq a v:ℂ)=((physicalOrbitNormSq N a v/(N:ℝ)^n-planarOrbitSq a v:ℝ):ℂ):=by
   rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,physicalOrbit_real]
 rw [E,Complex.norm_real,Real.norm_eq_abs,abs_le] at B
 constructor <;> nlinarith [B.1,B.2]
theorem actual_scalar_fock_kernel{N:ℕ}(hN:0<N)(hr:rowRatio N n<2)(a:Fin n→Label K 0)(v:P n→ℂ):scalarFockPacket N a v=0↔orbitAverage a v=0:=by
 constructor
 · intro H
   have B:=(actual_physical_orbit_bounds hN a v).1
   unfold physicalOrbitNormSq at B
   rw [H,gram_zero_left] at B
   simp only [Complex.zero_re,zero_div,planarOrbitSq] at B
   have hp:0<2-rowRatio N n:=sub_pos.mpr hr
   have hc:0<(Fintype.card (Stab a):ℝ):=by exact_mod_cast Fintype.card_pos (α:=Stab a)
   have h0:0≤eNormSq (orbitAverage a v):=by unfold eNormSq;positivity
   have E:eNormSq (orbitAverage a v)=0:=by
     by_contra H0
     exact (not_lt_of_ge B) (mul_pos hp (mul_pos hc (lt_of_le_of_ne h0 (Ne.symm H0))))
   funext s
   change (∑i:P n,‖orbitAverage a v i‖^2)=0 at E
   have D:‖orbitAverage a v s‖^2=0:=(Finset.sum_eq_zero_iff_of_nonneg (fun i (_:i∈univ)=>sq_nonneg ‖orbitAverage a v i‖)).mp E s (mem_univ _)
   exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero D)
 · intro H
   rw [←actual_scalar_fock_average N a v,H]
   simp [scalarFockPacket]
theorem actual_unique_invariant_packet{N:ℕ}(hN:0<N)(hr:rowRatio N n<2)(a:Fin n→Label K 0)(v w:P n→ℂ)(hv:orbitInvariant a v)(hw:orbitInvariant a w)(H:scalarFockPacket N a v=scalarFockPacket N a w):v=w:=by
 have T:scalarFockPacket N a (v-w)=scalarFockPacket N a v-scalarFockPacket N a w:=by simp [scalarFockPacket,Pi.sub_apply,sub_smul,sum_sub_distrib]
 have Z:scalarFockPacket N a (v-w)=0:=by rw [T,H,sub_self]
 have I:orbitInvariant a (v-w):=by intro p s;simp only [Pi.sub_apply,hv p s,hw p s]
 have E:=(actual_scalar_fock_kernel hN hr a (v-w)).mp Z
 rw [actual_average_fixed a (v-w) I] at E
 exact sub_eq_zero.mp E
#print axioms actual_orbit_average_contraction
#print axioms actual_scalar_fock_average
#print axioms actual_physical_orbit_bounds
#print axioms actual_scalar_fock_kernel
#print axioms actual_unique_invariant_packet
end AdS5CFT4.Protected.MultiFlavorJM

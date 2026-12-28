import AdS5CFT4.Moduli.D3ShellShearReadout
/-! The original trace contracts the actual five transverse scalar
directions orthonormally. Inclusive scalar-pair contribution to the
stress is five times the one-complex-scalar result, not an additional
identical-particle factor or a claim about vectors/fermions. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open StaticForce CoulombThreshold SoftRoot Finset Matrix
open AdS5CFT4.Gauge.Collider (Four)
open scoped BigOperators ComplexConjugate

theorem actual_mixed_shear {N:ℕ}{g:ℝ}(gp:0<g){a b:Fin N}(ab:a≠b)
 (u v:RealSix)(p q:ℂ):
 (∑I,((heavy g a b u p I)*(heavy g a b v q I)).trace.re)/g^2=
 dot u v*(p*conj q+conj p*q).re:=by
 have E(I:Fin 6):((heavy g a b u p I)*(heavy g a b v q I)).trace.re=
   g^2*(u I*v I)*(p*conj q+conj p*q).re:=by
  simp only [heavy,smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul,raw_trace_pair ab,smul_eq_mul,
   Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  ring
 simp_rw [E]
 rw [←sum_mul,←mul_sum,←dot]
 field_simp [gp.ne']

theorem actual_physical_flavor_trace {N:ℕ}{g:ℝ}(gp:0<g){a b:Fin N}(ab:a≠b)
 (B:FullScalarFrame)(i j:Fin 5)(p q:ℂ):
 (∑I,((heavy g a b (mode B i) p I)*(heavy g a b (mode B j) q I)).trace.re)/g^2=
 if i=j then (p*conj q+conj p*q).re else 0:=by
 rw [actual_mixed_shear gp ab,mode_orthonormal B]
 split_ifs <;>simp

def shearFlavorAmp(B:FullScalarFrame)(i j:Fin 5)(p q:Four→ℝ):ℂ:=
 (dot (mode B i) (mode B j):ℂ)*shearAmp p q

theorem actual_flavor_sum(B:FullScalarFrame)(p q:Four→ℝ):
 (∑i:Fin 5,∑j:Fin 5,Complex.normSq (shearFlavorAmp B i j p q))=
   5*Complex.normSq (shearAmp p q):=by
 have E(i j:Fin 5):Complex.normSq (shearFlavorAmp B i j p q)=
   if i=j then Complex.normSq (shearAmp p q) else 0:=by
  unfold shearFlavorAmp
  rw [mode_orthonormal B]
  split_ifs <;>simp
 simp_rw [E]
 simp [nsmul_eq_mul]
#print axioms actual_physical_flavor_trace
#print axioms actual_flavor_sum
end AdS5CFT4.Moduli.CoulombShear

namespace AdS5CFT4.Moduli.ShellNeutral
open Real Filter AdS5CFT4.Moduli.Multi.Shell
open scoped Topology
def fiveScalarShear(v a:ℝ)(u:FiveSphere):ℝ:=5*measuredShear v a u
theorem actual_five_shear_low {v:ℝ}(vp:0<v)(u:FiveSphere):
 Tendsto (fun a=>fiveScalarShear v a u/(2*a)^9) (𝓝[>]0) (𝓝 (1/(393216*π^2*v^5))) :=by
 have J:=(actual_low_shear_spectrum vp u).const_mul 5
 rw [show 5*(1/(1966080*π^2*v^5))=1/(393216*π^2*v^5) by ring] at J
 apply J.congr
 intro a
 unfold fiveScalarShear
 ring
#print axioms actual_five_shear_low
end AdS5CFT4.Moduli.ShellNeutral

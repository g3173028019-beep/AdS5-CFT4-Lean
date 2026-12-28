import AdS5CFT4.SUSY.BromwichMoments

/-! # The actual flat-space transform on the first three AdS contact shapes
For curvature parameter e=ℓ_s²/L² (setting ℓ_s=1 in the kinematic
variables), the third Mellin variable is 4+u/(2αe), not u/(2αe).
The tree-level c~λ²/(64π²g_s²) converts the overall factor to 1/32.
The Penedones identification of the limit with the string S-matrix
is external, but the integral, all curvature terms and limit here
are independently computed. See Chester–Pufu (2.11)–(2.13). -/
open Real Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.FlatLimit

abbrev Shape:=ℂ→ℂ→ℂ→ℂ
def contact0 : Shape:=fun _ _ _↦1
def contact2 : Shape:=fun s t u↦s^2+t^2+u^2
def contact3 : Shape:=fun s t u↦s*t*u
def crossArg (e:ℝ)(α k:ℂ):=k/(2*α*e)
def integrand (d:ℕ)(M:Shape)(s t u:ℝ)(e x:ℝ):=
    brom 6 x*(e:ℂ)^d*M (crossArg e (rate x) s) (crossArg e (rate x) t) (4+crossArg e (rate x) u)
def flat (d:ℕ)(M:Shape)(s t u:ℝ)(e:ℝ):ℂ:=(1/32)*∫x,integrand d M s t u e x
def k2 (s t u:ℝ):ℂ:=((s^2+t^2+u^2:ℝ):ℂ)
def k3 (s t u:ℝ):ℂ:=((s*t*u:ℝ):ℂ)

theorem physical_plane {s t u:ℝ}(K:s+t+u=0)(e:ℝ)(x:ℝ):
    crossArg e (rate x) s+crossArg e (rate x) t+(4+crossArg e (rate x) u)=4:=by
  unfold crossArg;rw [←add_div,show ((s:ℂ)+t)/(2*rate x*e)+(4+u/(2*rate x*e))=4+(((s:ℂ)+t)+u)/(2*rate x*e) by ring]
  rw [←Complex.ofReal_add,←Complex.ofReal_add,K];simp

theorem decompose2 (s t u:ℝ){e:ℝ}(he:e≠0)(x:ℝ):integrand 2 contact2 s t u e x=
    k2 s t u/4*brom 8 x+4*e*u*brom 7 x+16*(e:ℂ)^2*brom 6 x:=by
  unfold integrand contact2 crossArg brom k2;push_cast
  field_simp [rate_nz x,Complex.ofReal_ne_zero.mpr he];ring

theorem decompose3 (s t u:ℝ){e:ℝ}(he:e≠0)(x:ℝ):integrand 3 contact3 s t u e x=
    k3 s t u/8*brom 9 x+(e:ℂ)*s*t*brom 8 x:=by
  unfold integrand contact3 crossArg brom k3;push_cast
  field_simp [rate_nz x,Complex.ofReal_ne_zero.mpr he];ring

theorem amplitude0 (s t u:ℝ)(e:ℝ):flat 0 contact0 s t u e=1/(32*120):=by
  unfold flat integrand contact0
  simp only [pow_zero,mul_one];change (1/32:ℂ)*moment (4+2)=_
  rw [bromwich];norm_num

theorem amplitude2 (s t u:ℝ){e:ℝ}(h:e≠0):flat 2 contact2 s t u e=
    (1/32)*(k2 s t u/(4*5040)+4*e*u/720+16*(e:ℂ)^2/120):=by
  unfold flat;simp_rw [decompose2 s t u h]
  have I:Integrable (fun x:ℝ↦ k2 s t u/4*brom 8 x+4*e*u*brom 7 x):=((brom_int 6).const_mul _).add ((brom_int 5).const_mul _)
  rw [integral_add I ((brom_int 4).const_mul _),
    integral_add ((brom_int 6).const_mul _) ((brom_int 5).const_mul _)]
  simp only [integral_const_mul];change (1/32:ℂ)*(k2 s t u/4*moment (6+2)+4*e*u*moment (5+2)+16*(e:ℂ)^2*moment (4+2))=_
  rw [bromwich,bromwich,bromwich];norm_num;ring

theorem amplitude3 (s t u:ℝ){e:ℝ}(h:e≠0):flat 3 contact3 s t u e=
    (1/32)*(k3 s t u/(8*40320)+(e:ℂ)*s*t/5040):=by
  unfold flat;simp_rw [decompose3 s t u h]
  rw [integral_add ((brom_int 7).const_mul _) ((brom_int 6).const_mul _)]
  simp only [integral_const_mul];change (1/32:ℂ)*(k3 s t u/8*moment (7+2)+e*s*t*moment (6+2))=_
  rw [bromwich,bromwich];norm_num;ring

theorem flat2 (s t u:ℝ):Tendsto (flat 2 contact2 s t u) (𝓝[≠] 0) (𝓝 (k2 s t u/(32*4*5040))):=by
  have C:Continuous (fun e:ℝ↦(1/32:ℂ)*(k2 s t u/(4*5040)+4*e*u/720+16*(e:ℂ)^2/120)):=by fun_prop
  have T:=(C.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have L:k2 s t u/(32*4*5040)=(1/32:ℂ)*(k2 s t u/(4*5040)):=by ring
  rw [L];simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_pow (by decide:2≠0),zero_div,add_zero] at T
  apply T.congr';filter_upwards [self_mem_nhdsWithin] with e he;exact (amplitude2 s t u he).symm

theorem flat3 (s t u:ℝ):Tendsto (flat 3 contact3 s t u) (𝓝[≠] 0) (𝓝 (k3 s t u/(32*8*40320))):=by
  have C:Continuous (fun e:ℝ↦(1/32:ℂ)*(k3 s t u/(8*40320)+(e:ℂ)*s*t/5040)):=by fun_prop
  have T:=(C.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have L:k3 s t u/(32*8*40320)=(1/32:ℂ)*(k3 s t u/(8*40320)):=by ring
  rw [L];simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_pow (by decide:2≠0),zero_div,add_zero] at T
  apply T.congr';filter_upwards [self_mem_nhdsWithin] with e he;exact (amplitude3 s t u he).symm

#print axioms amplitude2
#print axioms flat3
end AdS5CFT4.SUSY.FlatLimit

import AdS5CFT4.Protected.TwistTwoChargedFlavorSource
import AdS5CFT4.Protected.TwistTwoCollinearSeries
/-! Assemble the actual color/polarization source and the separated
box, retaining the finite leading-twist coefficient. Coupling
a=gYM² N/(8π²); strip U and (N²−1)^−1. This is a physical
perturbative harmonic-insertion source, not an assumption about
the values of individual OPE coefficients. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Real Filter
open scoped Topology
open AdS5CFT4.Protected.CubicColor (measuredBox)

def shape(U V:ℝ):ℝ:=4*U+(V-U-1)+(1-U-V)/V+(U-V-1)*U/V
def shape0(z:ℝ):ℝ:=z^2/(1-z)
def restShape(U z:ℝ):ℝ:=3-1/(1-z)+(U-(1-z)-1)/(1-z)

lemma literal_shape(U V:ℝ): mixedExtract (loopPolynomial U V)=U*shape U V:=by
 have H:=actual_extracted_loop U V
 unfold shape
 linarith only [H,show U*(4*U+(V-U-1)+(1-U-V)/V+(U-V-1)*U/V)=
  4*U^2+(V-U-1)*U+(1-U-V)*U/V+(U-V-1)*U^2/V by ring]

lemma physical_loop_scale {N:ℕ}(hN:2≤N)(U V g:ℝ):
  (g^2/(16*π^2)*(-(8:ℝ)*N/((N:ℝ)^2-1)))*(mixedExtract (loopPolynomial U V)/4)=
  -(g^2*N/(8*π^2))/((N:ℝ)^2-1)*(U*shape U V):=by
 rw [literal_shape]
 ring

lemma shape_split(U z:ℝ)(hz:z≠1):shape U (1-z)=shape0 z+U*restShape U z:=by
 have H:1-z≠0:=sub_ne_zero.mpr (Ne.symm hz)
 unfold shape shape0 restShape
 field_simp [H];ring

lemma actual_box_times_u{z:ℝ}(hz:0≤z)(h1:z<1):
 Tendsto (fun u:ℝ=>u*measuredBox u (1-z)) (𝓝[>]0) (𝓝 0):=by
 have A:Tendsto (fun u:ℝ=>u) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have B:=actual_collinear_finite hz h1
 have C:=tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
 simp only [rpow_one] at C
 have E:=((A.mul B).sub (C.mul_const (colLog z))).add (A.mul_const (colConst z))
 convert E using 1
 · funext u;ring
 · ring

theorem actual_source_finite{z:ℝ}(hz:0≤z)(h1:z<1):
 Tendsto (fun u:ℝ=>-shape u (1-z)*measuredBox u (1-z)-
   shape0 z*(log u*colLog z-colConst z)) (𝓝[>]0) (𝓝 0):=by
 have A:Tendsto (fun u:ℝ=>u) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have B:Tendsto (fun u:ℝ=>restShape u z) (𝓝[>]0) (𝓝 (restShape 0 z)):=by
  unfold restShape
  exact tendsto_const_nhds.add (((A.sub_const (1-z)).sub_const 1).div_const (1-z))
 have E:=((actual_collinear_finite hz h1).const_mul (-shape0 z)).sub (B.mul (actual_box_times_u hz h1))
 convert E using 1
 · funext u
   rw [shape_split _ _ h1.ne];ring
 · ring

theorem actual_tree_leading {d z:ℝ}(hd:d≠0)(h1:z<1):
 Tendsto (fun u:ℝ=>d*(u+(1/d)*(1+1/(1-z)+u/(1-z)))) (𝓝[>]0) (𝓝 (1+1/(1-z))):=by
 have A:Tendsto (fun u:ℝ=>u) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have B:=(A.div_const (1-z)).const_add (1+1/(1-z))
 have E:=(A.add (B.const_mul (1/d))).const_mul d
 convert E using 1
 · simp [hd, mul_assoc]

#print axioms literal_shape
#print axioms physical_loop_scale
#print axioms actual_source_finite
#print axioms actual_tree_leading
end AdS5CFT4.Protected.HighSpin.FiniteOPE

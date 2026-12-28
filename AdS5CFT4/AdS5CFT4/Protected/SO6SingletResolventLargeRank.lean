import AdS5CFT4.Protected.SO6SingletResolventPole
/-! First lost double-trace spectral weight at large rank. The
already established negative-branch scaling r=u*y, y→−20
(u=N⁻²) is the explicit weak physical input. An exact polynomial
factorization makes the residue derivative independent of the
next root correction. -/
noncomputable section
namespace AdS5CFT4.Protected.SingletResolve
open Filter Set
open scoped Topology

def denominator(u y:ℝ):ℝ:=(u-3)*dP u (u*y)
def weightJet(u y:ℝ):ℝ:=
 -3*u^3*y^3+9*u^2*y^3+74*u^2*y^2+160*u^2*y-150*u*y^2-1484*u*y-3840*u+564*y+8256

theorem exact_weight_jet(u y:ℝ):
 numerator u (u*y)-denominator u y=u*weightJet u y:=by
 unfold numerator denominator dP weightJet
 ring

theorem pole_weight_difference(u y:ℝ)(hu:u≠0)(hd:denominator u y≠0):
 (poleWeight u (u*y)-1)/u=weightJet u y/denominator u y:=by
 change (numerator u (u*y)/denominator u y-1)/u=_
 rw [show numerator u (u*y)/denominator u y-1=(numerator u (u*y)-denominator u y)/denominator u y by
   field_simp [hd]]
 rw [exact_weight_jet]
 field_simp [hu,hd]

theorem actual_weight_first_correction {α:Type*}{l:Filter α}
 (u y:α→ℝ)(U:Tendsto u l (𝓝 0))(Y:Tendsto y l (𝓝 (-20)))
 (Unz:∀ᶠ a in l,u a≠0):
 Tendsto (fun a=>(poleWeight (u a) (u a*y a)-1)/u a) l (𝓝 (-21/8:ℝ)):=by
 have C:Continuous (fun p:ℝ×ℝ=>weightJet p.1 p.2):=by unfold weightJet;fun_prop
 have D:Continuous (fun p:ℝ×ℝ=>denominator p.1 p.2):=by unfold denominator dP;fun_prop
 have Q:Tendsto (fun a=>weightJet (u a) (y a)) l (𝓝 (-3024:ℝ)):=by
   have E:weightJet 0 (-20)=-3024:=by norm_num [weightJet]
   simpa only [Function.comp_def,E] using (C.continuousAt (x:=(0,-20)).tendsto.comp (U.prodMk_nhds Y))
 have R:Tendsto (fun a=>denominator (u a) (y a)) l (𝓝 (1152:ℝ)):=by
   have E:denominator 0 (-20)=1152:=by norm_num [denominator,dP]
   simpa only [Function.comp_def,E] using (D.continuousAt (x:=(0,-20)).tendsto.comp (U.prodMk_nhds Y))
 have T:=Q.div R (by norm_num)
 have W:∀ᶠ a in l,0<denominator (u a) (y a):=R.eventually (Ioi_mem_nhds (by norm_num))
 rw [show (-3024:ℝ)/1152= -21/8 by norm_num] at T
 apply T.congr'
 filter_upwards [Unz,W] with a ha hb
 exact (pole_weight_difference (u a) (y a) ha hb.ne').symm

theorem planar_weight_limit {α:Type*}{l:Filter α}
 (u y:α→ℝ)(U:Tendsto u l (𝓝 0))(Y:Tendsto y l (𝓝 (-20)))
 (Unz:∀ᶠ a in l,u a≠0):
 Tendsto (fun a=>poleWeight (u a) (u a*y a)) l (𝓝 1):=by
 have H:=actual_weight_first_correction u y U Y Unz
 have A:=H.mul U
 have B:=A.add (tendsto_const_nhds (x:=(1:ℝ)):Tendsto (fun _ :α=>(1:ℝ)) l (𝓝 1))
 simp only [mul_zero,zero_add] at B
 apply B.congr'
 filter_upwards [Unz] with a ha
 field_simp [ha] <;>ring

#print axioms exact_weight_jet
#print axioms actual_weight_first_correction
#print axioms planar_weight_limit
end AdS5CFT4.Protected.SingletResolve

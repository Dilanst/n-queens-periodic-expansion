import ReinasFila.LocalMeta
import ReinasFila.Base
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

theorem padreActivo {D : DatosTC n} (hd : X.desvio = totalTC D)
    {π : OrdenFila n} {a : Historia n} (ha : a ∈ tramoReal π ((para X b ρ).F π) t)
    (h : radioVista D (vista π a) < ρ) :
    a.1 = t ∧ ParcialLegal π t a.2 ∧ sinSalida π ((para X b ρ).F π) t a.2 ∧
      totalTC D π t a.2 < ρ := by
  rw [leyRadioVista,← hd] at h
  obtain ⟨_,hl,hs,he⟩ := memTramo.mp ha
  have ht : a.1 = t := he.resolve_right (not_le.mpr h)
  rw [ht] at hl hs h
  rw [hd] at h
  exact ⟨ht,hl,hs,h⟩

theorem arista : LeyArista := by
  intro n t D X b ρ hd hn v ha y hy
  obtain ⟨π,a⟩ := y
  obtain ⟨hy',he⟩ := memFibra.mp hy
  let F := (para X b ρ).F π
  change ⟨π,a⟩ ∈ (univ : Finset (OrdenFila n)).sigma
    (fun σ => tramoReal σ ((para X b ρ).F σ) (t+1)) at hy'
  have hm : a ∈ tramoReal π F (t+1) := (mem_sigma.mp hy').2
  let u := prevReal π t a
  change vista π u = v at he
  have hp : u ∈ tramoReal π F t := (ReinasPaso.salida π F t).2.2.1 t a hm
  have hr : radioVista D (vista π u) < ρ := he.symm ▸ ha
  obtain ⟨ht,hl,hs,hx⟩ := padreActivo hd hp hr
  have hv : u.2 = v.1.2 := congrArg (fun w : Vista n => w.1.2) he
  have hf : ¬ F u.1 u.2 := by
    change ¬ρ ≤ X.desvio π u.1 u.2
    rw [hd,ht]
    exact not_le.mpr hx
  have hc : a ∈ hijosReales π F t u := mem_filter.mpr ⟨hm,rfl⟩
  rw [((bifurca π F t u hp).2 hf).2] at hc
  obtain ⟨z,hz,hza⟩ := mem_image.mp hc
  rw [casillasHijos π t hn u.2 hl] at hz
  obtain ⟨k,hk,hkz⟩ := mem_image.mp hz
  have hv' : v = vista π (t,v.1.2) := by
    rw [← ht,← hv]
    exact he.symm
  refine ⟨hv',?_,?_,k,?_,?_⟩
  · exact hv ▸ hl
  · exact hv ▸ hs
  · exact hv ▸ hk
  · change a = (t+1,coloca π t hn v.1.2 k)
    rw [← hv,hkz,hza]

theorem casillasDesdeMedia (media : LeyMediaCondicional) : LeyDesdeCasillas := by
  intro n J ι X D b ρ C c γ U A B F hd hx hr hz hc
  refine ⟨hc.arranque,?_,?_,?_⟩
  · intro t ht x h
    obtain ⟨⟨π,a⟩,ha,_,he⟩ := h
    change vista π a = x at he
    change ⟨π,a⟩ ∈ (univ : Finset (OrdenFila n)).sigma
      (fun σ => tramoReal σ ((para X b ρ).F σ) t) at ha
    obtain ⟨hk,hl,hs,_⟩ := memTramo.mp (mem_sigma.mp ha).2
    rw [← he,leyRadioVista]
    exact hc.domina π a.1 (hk.trans ht) a.2 hl hs
  · intro i t ht x hl y hy _
    have hn : t < n := ht.trans_le (Nat.sub_le _ _)
    obtain ⟨he,hp,hs,k,hk,hf⟩ := arista hd hn x hl y hy
    have hg := hl
    rw [he,leyRadioVista] at hg
    have hq : y.1 ⟨t,hn⟩ ∈ (filasRuta y.1 t)ᶜ := by simp [filasRuta]
    have hh := hc.salto i y.1 t ht x.1.2 hp hs hg _ hq k hk
    rw [leyInserta,← hf,← he] at hh
    exact hh
  intro i t ht x ha hl
  obtain ⟨⟨π,a⟩,hy,hw,he⟩ := ha
  change vista π a = x at he
  subst x
  have reach : llegaHC (tablero X b ρ) t (vista π a) := ⟨⟨π,a⟩,hy,hw,rfl⟩
  change ⟨π,a⟩ ∈ (univ : Finset (OrdenFila n)).sigma
    (fun σ => tramoReal σ ((para X b ρ).F σ) t) at hy
  obtain ⟨hk,hp,hs,hg⟩ := padreActivo (b:=b) (ρ:=ρ) (t:=t) hd (mem_sigma.mp hy).2 hl
  let f := cambio (F i) (vista π a)
  have hn : t < n := ht.trans_le (Nat.sub_le _ _)
  have hpos : (0 : ℝ) < (↑(n-t) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  have hmean := media hd hx hr hz ht π a hk hg reach f
  have hbound := hc.deriva i π t ht a.2 hp hs hg
  have heq : (t,a.2) = a := Prod.ext hk.symm rfl
  rw [heq] at hbound
  let L := tablero X b ρ
  change |∑ y ∈ fibraHC L t (vista π a), (L.peso y : ℝ) * f (L.leer y)| ≤ _
  rw [← leyMediaReal,abs_mul,abs_of_nonneg (NNReal.coe_nonneg _),leyRadioVista,hk]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  rw [hmean,abs_div,abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr (by rw [mul_comm (A * _)]; exact hbound)

end
end ReinasFila

import ReinasEtiquetas.Siete
import ReinasEtiquetas.Ejes


/-! Transferencia de orden dos. Se combina el precio de las inserciones
de un sitio y dos sitios antes de tomar el valor absoluto. -/
namespace ReinasEtiquetas.Fila
open ReinasEmpareja ReinasMetas ReinasFibras.Insercion ReinasUnica.Bloques ReinasComponentes ReinasDiscos
open Finset ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre
open ReinasCorrespondencia ReinasMascara ReinasExtraccion ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRecorte ReinasFisica
open ReinasRetorno.Cierre (ordinario precio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 2000

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

include Y in
theorem contacto {a e : Finset ℕ} (ha : a ∈ fibrasFila (catalogo n D) L)
    (he : e ∈ fibrasFila (catalogo n D) L) :
    UnSitio.contacto n s L R C a (a ∩ e) =
    if (a ∩ e).card = 4 then Ejes.constante else 0 := by
  by_cases hz : (a ∩ e).card ≤ 1
  · rw [UnSitio.contactoNulo _ _ _ _ _ _ hz,if_neg (by omega)]
  rcases (Ordinarios.hastaCuatro ha).eq_or_lt with h₁|h
  · obtain ⟨i,j,rfl⟩ : ∃ i j : Fin n, a = cuatro i j := by
      rcases Peso.clasifica ha with h|h|⟨i,_,j,_,rfl⟩
      · exact h
      · omega
      have hl := card_insert_le i ({j} : Finset ℕ)
      rw [card_singleton] at hl
      omega
    rcases Peso.clasifica he with ⟨u,v,rfl⟩|he'|⟨u,hu,v,hv,rfl⟩
    · have ht : (i,j) = (u,v) := by
        by_contra hn'
        exact hz (encuentro i j u v hn')
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
      rw [inter_self,if_pos h₁,Ejes.completo Y i j ha]
    · exact False.elim (hz ((card_le_card inter_subset_right).trans he'))
    have ht : cuatro i j ∩ {u,v} = ({u,v}:Finset ℕ) := by
      apply eq_of_subset_of_card_le inter_subset_right
      have hl := card_insert_le u ({v} : Finset ℕ)
      rw [card_singleton] at hl
      omega
    have hf : u ∈ cuatro i j := (mem_inter.mp (show u ∈ cuatro i j ∩ {u,v} by rw [ht];simp)).1
    have hg : v ∈ cuatro i j := (mem_inter.mp (show v ∈ cuatro i j ∩ {u,v} by rw [ht];simp)).1
    obtain ⟨hR,hC⟩ := cortesCuatro (show cuatro i j ⊆ L from (mem_filter.mp ha).2)
    have hu' : u = i.val := mem_singleton.mp (by rw [←hR];exact mem_inter.mpr ⟨hf,hu⟩)
    have hv' : v = n+j.val := mem_singleton.mp (by rw [←hC];exact mem_inter.mpr ⟨hg,hv⟩)
    have hl := card_insert_le u ({v} : Finset ℕ)
    rw [card_singleton] at hl
    rw [ht,if_neg (by omega),hu',hv',Ejes.parNulo Y i j ha]
  have ht := (card_le_card (inter_subset_left : a ∩ e ⊆ a)).trans_lt h
  rw [UnSitio.contactoCasilla _ _ _ _ _ _ _ h.ne,if_neg ht.ne]

def coef : ℂ := Ejes.constante + Ordinarios.constante

include Y in
theorem dosAtomos {a e : Finset ℕ} (ha : a ∈ fibrasFila (catalogo n D) L)
    (he : e ∈ fibrasFila (catalogo n D) L) :
    UnSitio.contacto n s L R C a (a ∩ e) +
    (if (a ∩ e).card = 4 then Ordinarios.constante else 0) =
    -coef * Peso.localPar R C (a ∩ e) := by
  rw [contacto Y ha he, ReinasFisica.Cierre.objetivoPorPar Y ha he,coef]
  split <;> ring

theorem exacta (hn : 0 < ordenInsercion J n) :
    ordinario Y = -coef * (((2*r:ℝ):ℂ)^2 * precio Y) := by
  have he : UnSitio.precio Y + Ordinarios.precio Y = -coef * precio Y := by
    rw [UnSitio.porInterseccion,Ordinarios.porPares,Peso.porAtomos]
    simp only [←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun e he => ?_
    rw [←add_mul,←add_mul,dosAtomos Y ha he]
    ring
  dsimp only [ReinasRetorno.Cierre.ordinario]
  rw [mul_add,UnSitio.fisica Y hn,Ordinarios.fisica Y hn,←mul_add,he]
  ring

theorem criterio (hn : 0 < ordenInsercion J n) :
    ordinario Y = ((2*r:ℝ):ℂ)^2 * precio Y ↔
    coef = -1 ∨ ((2*r:ℝ):ℂ)^2 * precio Y = 0 := by
  rw [exacta Y hn,←sub_eq_zero,← sub_one_mul,mul_eq_zero]
  exact or_congr (by constructor <;> intro h <;> linear_combination -h) Iff.rfl

theorem universal (hn : 0 < ordenInsercion J n) (hp : ((2*r:ℝ):ℂ)^2 * precio Y ≠ 0)
    (hy : ordinario Y = ((2*r:ℝ):ℂ)^2 * precio Y) :
    coef = -1 :=
  ((criterio Y hn).mp hy).resolve_right hp

theorem siete : coef = Ejes.constante +
    (Siete.importe .sin + Siete.importe .simple + Siete.importe .doble + Siete.importe .cuatro +
      Siete.importe .fijos + Siete.importe .libre + Siete.importe .mixto) := by
  rw [coef,Siete.particion]


def marca (Y : DatosRama n s J p b B K r D L R C w) : Prop :=
  ((2*r:ℝ):ℂ)^2 * ((s:ℂ) * (ReinasRetorno.Marca.ordinarios Y - ReinasRetorno.Marca.cruces Y) +
    Pares.sobrante (catalogo n D) L (ReinasRetorno.Marca.masas Y) / 2) = 0

theorem separa (hn : 2 ≤ ordenInsercion J n) :
    ReinasFisica.Cierre.contactosDos Y ↔
      (coef = -1 ∨ ((2*r:ℝ):ℂ)^2 * precio Y = 0) ∧ marca Y := by
  rw [ReinasFisica.Cierre.anterior Y hn]
  exact and_congr (criterio Y (by omega)) Iff.rfl

theorem soloMarca (hn : 2 ≤ ordenInsercion J n) (hc : coef = -1) :
    ReinasFisica.Cierre.contactosDos Y ↔ marca Y := by
  rw [separa Y hn]
  exact and_iff_right (Or.inl hc)

end
end ReinasEtiquetas.Fila


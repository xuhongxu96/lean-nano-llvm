// How far loading or a check is, along the toolbar's bottom edge: a bar that fills while the
// fraction is known, and a segment that sweeps while it is not.

export function ProgressBar({ label, fraction }: { label: string; fraction?: number }) {
  const known = fraction !== undefined
  return <div className={known ? 'progress' : 'progress indeterminate'} role="progressbar" aria-label={label}
    aria-valuemin={0} aria-valuemax={100} aria-valuenow={known ? Math.round(fraction * 100) : undefined}>
    <div style={known ? { width: `${fraction * 100}%` } : undefined} />
  </div>
}
